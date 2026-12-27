module

public import ConLeche.Verify.Inductives.OpsW
public import ConLeche.Model.OpsSound
public import ConLeche.Model.Inductives.GenWalkBlkRun
public import ConLeche.Model.Inductives.GenBlockFields
public import ConLeche.Model.Inductives.GenWOutRun
import ConLeche.Model.Inductives.GenExtraRun
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Model.Inductives.ContKey
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Inductives.RunEnv
import ConLeche.Model.Inductives.GenRecTyping
import ConLeche.Model.Inductives.GenClsRhs
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.Sound
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.EnvExt
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Verify.Inductives.NestContInv

public section

/-!
# The outside keys' resolution kit (task NOTERM, wave B, L5 Gen bulk, W5)

Model-free facts about the class check's typing of an outside class's key against its family
(`familyKeyCheck` at the formers' environment, `targetMajorPins_key`), consumed by the node
route (`GenNodeTieRun`):

* the key check moves to the constructors' environment (`checkSpineAt_ext`: the knot at an
  extension, `knot_ext`), its subjects resolving at the formers' environment — the family
  telescope (`familyTelescope_res`: the stored type or its reduct) and the key's parameters
  (`Infer.rnf`: an inferred term's constants resolve, annotations forgotten);
* `genRun_out_key` — the key was checked; `genRun_preWD` — the prefix's domains are graded at
  every fit of the prefix.

An outside class's rule parameters do not go through the key: they fit the constructor's
parameter binders by the stored recursor type's inference (`genRun_fit1_out`,
`GenOutFit1.lean`), so no comparison of the recorded family's parameter telescope with its
reduct's is needed (at a definition-headed family the value does not decide it stage by stage).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape TargetMajor
  ClassGen ClassRead NestFieldKind GenRecRun mkFEnv σ₀ ρ₀ pureOps)
open ConLeche.Verify (Res EnvExt KR res_forall res_instantiate1 res_open res_abstract1 res_inst)

universe w

variable {V : Type w} [SetTheory V]
set_option linter.unusedSectionVars false
variable {ops : ConLeche.CheckerOps ConLeche.CheckM} [hWO : ConLeche.OpsW ops]

/-! ## 1. Resolution at the formers' environment (model-free) -/

section Res

omit [SetTheory V]

/-- The variables an opening introduces resolve. -/
theorem res_openPisAtFvars_fvs {env : Env} :
    ∀ (n : Nat) {e : Expr} (i : Nat) {fvs : List Expr} {b : Expr},
      Res env e → ConLeche.openPisAtFvars n e i = some (fvs, b) → ∀ x ∈ fvs, Res env x
  | 0, _, _, _, _, _, h => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; intro x hx; exact nomatch hx
  | n + 1, e, i, fvs, b, he, h => by
    cases e with
    | forallE dom body =>
      obtain ⟨hd, hb⟩ := res_forall.mp he
      simp only [ConLeche.openPisAtFvars] at h
      split at h
      · rename_i fvs' e' heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa [Res, Expr.constsResolve] using hd
        · exact res_openPisAtFvars_fvs n (i + 1) (res_open hd hb) heq x hx
      · exact nomatch h
    | _ => simp [ConLeche.openPisAtFvars] at h

/-- **A telescope of reductions resolves** where its subject does (the knot's results resolve,
`knot_ext` at the reflexive extension). -/
theorem res_whnfTelescope {env : Env} (hx : EnvExt env env) :
    ∀ (n i : Nat) {e : Expr} {bs : List Expr} {s : Level}, Res env e →
      ConLeche.whnfTelescope ops env i n e = .ok (bs, s) →
      Res env (ConLeche.closeTelescope bs i (.sort s))
  | 0, i, e, bs, s, he, h => by
    unfold ConLeche.whnfTelescope at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ConLeche.closeTelescope, Res, Expr.constsResolve]
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, i, e, bs, s, he, h => by
    unfold ConLeche.whnfTelescope at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    rename_i w hw
    have hres : Res env w := ((ConLeche.Verify.knot_ext .verified hx false).whnf i he).2 w (ConLeche.OpsW.pure hw)
    split at h
    · rename_i dom body
      obtain ⟨hd, hb⟩ := res_forall.mp hres
      split at h
      · simp at h
      rename_i q hq
      obtain ⟨bs', s'⟩ := q
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := res_whnfTelescope hx n (i + 1) (res_open hd hb) hq
      simp only [ConLeche.closeTelescope, Res, Expr.constsResolve, Bool.and_eq_true]
      exact ⟨hd, res_abstract1 i _ 0 ih⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **A family telescope resolves** where the family's stored type does. -/
theorem familyTelescope_res {env : Env} (hx : EnvExt env env) {cv : ConstantVal}
    {caps : IndCaps} {ty : Expr} (hr : Res env cv.type)
    (h : ConLeche.familyTelescope ops env cv caps = .ok ty) : Res env ty := by
  rcases ConLeche.familyTelescope_cases h with ⟨-, rfl⟩ | ⟨-, cvR, hred, rfl⟩
  · exact hr
  · unfold ConLeche.reducedFormer at hred
    simp only [bind, Except.bind] at hred
    split at hred
    · simp at hred
    rename_i q hq
    obtain ⟨bs, s⟩ := q
    simp only [pure, Except.pure, Except.ok.injEq] at hred
    subst hred
    exact res_whnfTelescope hx _ 0 hr hq

end Res

/-! ## 2. The run's outside keys -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

omit [SetTheory V] in
/-- **An outside class's key was typed against its family** at the formers' environment, at the
block's parameters (`targetMajorPins_key`). -/
theorem genRun_out_key
    (R : GenRecRun ops (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {c : Nat} (hc : c < out.length) (hm : (genCi R.g R.rd c).member = none) :
    R.Ms[genClsOf R.rd c]? = some (genCi R.g R.rd c) ∧
    ConLeche.familyKeyCheck ops envI envI.find? pp.nP (genCi R.g R.rd c).ind
      (genCi R.g R.rd c).lvls (genCi R.g R.rd c).ds = .ok () := by
  have hlt : genClsOf R.rd c < R.Ms.length :=
    genRun_cls_lt R (by simpa [ConLeche.tgtRs] using hc)
  have hM : R.Ms[genClsOf R.rd c]? = some (genCi R.g R.rd c) := by
    show R.Ms[genClsOf R.rd c]? = some (R.Ms.getD (genClsOf R.rd c) default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  refine ⟨hM, ?_⟩
  obtain ⟨hlen, hall⟩ := ConLeche.classesNfs_run R.hMs
  have hi : genClsOf R.rd c < R.Ms₀.length := by rw [← hlen]; exact hlt
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, R.Ms₀[genClsOf R.rd c]? = some M₀ :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨nfs, hMs, -⟩ := hall _ M₀ hM₀
  rw [hM] at hMs
  have he := Option.some.inj hMs
  have hpin := ConLeche.classMajors_pins R.hMs₀ M₀ (List.mem_of_getElem? hM₀)
  have hm₀ : M₀.member = none := by rw [he] at hm; exact hm
  have hkey := ConLeche.targetMajorPins_key hpin hm₀
  rw [ConLeche.mkFEnv_env,
    show (mkFEnv envI).find? = envI.find? from funext (ConLeche.mkFEnv_find? envI)] at hkey
  rw [he]
  exact hkey

/-- **The prefix's domains are graded at every fit of the prefix** (the stored recursor type's
grading, `classConstOk_wdTy`, opened: `genRun_pinDs`'s step). -/
theorem genRun_preWD
    (R : GenRecRun ops (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OpsAt ops envC mC.M) (hg : ConLeche.ClassGenScoped R.g)
    {c : Nat} (hc : c < out.length) (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) {j : Nat} (hj : j < R.g.pre.length) :
    Sem.WellDenotedTy mC.M ψ (setFs σ₀ 0 xs) ρ₀ (R.g.pre.getD j default) := by
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, -, hgty, -, -, hok, -⟩ := R.out_at hc
  have hcl : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hmot0 : R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ cls).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    rw [← hcl]
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  obtain ⟨ifs, maj, hmaj, -, hTeq, -, -⟩ := ConLeche.classGenRecTy_spec hg hgty
  have hok' := closeOk_classGenRecTy hg hmaj hmot0
  obtain ⟨-, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hWT : Sem.WellDenotedTy mC.M ψ σ₀ ρ₀ gty :=
    classConstOk_wdTy (hoff.cl ψ) hok
  rw [hTeq] at hWT
  have hWO := wdOpen_of_WDTy_closeTelescope ρ₀ _ _ σ₀ 0 hok' hWT
  rw [List.append_assoc, wdOpen_append] at hWO
  have h := wdOpen_dom_at hWO hj (FitsS_openTele_take ρ₀ hfit j)
  have hsj := hpreS j _ (List.getElem?_eq_getElem hj)
  rw [← getD_of_lt default hj] at hsj
  have hag' : ∀ l, l < j → setFs σ₀ 0 (xs.take j) l = setFs σ₀ 0 xs l :=
    fun l hl => setFs_take_agree_at (by omega)
  exact ⟨(WD_congr_σ hag' ρ₀ hsj.1.fvarsBelow).mp h.1,
    by rw [← eval_congr_σ hag' ρ₀ hsj.1.fvarsBelow]; exact h.2⟩

end Run

end ConLeche.Model
