module

public import ConLeche.Verify.Inductives.OpsW
public import ConLeche.Model.OpsSound
public import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenSplit
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.Inductives.ContKey
import ConLeche.Model.Inductives.GenWOutRun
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
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Semantics.BasisTypesEq
import ConLeche.Verify.Level

public section

/-!
# An outside class's parameters at the run

`genRun_classFamFit` — the class check typed an outside class's parameters against its family's
telescope (`familyKeyCheck`, at the formers' environment); at every fit of the generator's prefix
they fit that telescope in the constructors' model, and each is graded there.  Read by the rules'
rows (`genRun_pinDs`) and by the nodes' frame tie (`genRun_nodeKeyFit`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor ClassGen
  ClassRead GenRecRun NestCtx PosTree mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]
set_option linter.unusedSectionVars false
variable {ops : ConLeche.CheckerOps ConLeche.CheckM} [hWO : ConLeche.OpsW ops]

/-! ## The class's half of the shared telescope -/

section ClassFam

open ConLeche.Verify (Res EnvExt res_inst)

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List ConLeche.NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **An outside class's parameters fit its family telescope at the class's levels** (the class
check's `familyKeyCheck` at the formers' environment moved to the constructors' environment and
read on values (`OpsAt.sub`), the outside key's certificate route of `GenOutLive.lean`), a
telescope of types (`teleTy_of_WD`). -/
theorem genRun_classFamFit (m : EnvModel V env) (hoff : OpsAt ops env m.M)
    (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds ops env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt ops env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun ops env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun ops env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hoffC : OpsAt ops (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M)
    (hcovC : LfpCover mC []) (DB : LfpDatum V)
    (R : GenRecRun ops (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) {xs : List V} (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    {c : Nat} (hc : c < out.length) (hm : (genCi R.g R.rd c).member = none) :
    ∃ cv caps tyC,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (genCi R.g R.rd c).ind =
        some (.indInfo cv caps) ∧
      ConLeche.familyTelescope ops
        (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) cv caps = .ok tyC ∧
      TeleTy (teleS mC.M ψ (genCi R.g R.rd c).ds.length
        (tyC.instantiateLevelParams cv.levelParams (genCi R.g R.rd c).lvls)) ∧
      FitsS (teleS mC.M ψ (genCi R.g R.rd c).ds.length
          (tyC.instantiateLevelParams cv.levelParams (genCi R.g R.rd c).lvls))
        ((genCi R.g R.rd c).ds.map (eval mC.M ψ (prefixVal xs) ρ₀)) ∧
      ∀ d ∈ (genCi R.g R.rd c).ds, WellDenoted mC.M ψ (setFs σ₀ 0 xs) ρ₀ d := by
  -- the formers' environment and its extension
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have hS₁ : ConLeche.Verify.StoredFacts env₁ :=
    EnvModel.storedFacts m₁ (natFacts_formers hN hInd hAt hresM)
  have hx : EnvExt env₁ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) :=
    envExt_blockCtors hS₁ hCtors
  have hx₁ : EnvExt env₁ env₁ := .refl hS₁
  have hfindI : ∀ n cv caps,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) →
      env₁.find? n = some (.indInfo cv caps) :=
    fun _ _ _ h => ConLeche.Semantics.consBlockCtors_find?_indInfo h
  -- the class's record
  obtain ⟨hrec, hlv, hdl, -, -⟩ :=
    genRun_outLink R mC hoffC hcovC DB hfindI c hc hm
  generalize genOutDc mC DB R.g R.rd c = D at hrec hdl
  generalize genOutMc mC DB R.g R.rd c = mm at hrec
  generalize genOutCvc mC DB R.g R.rd c = cv at hrec hlv
  obtain ⟨hRun, hkey⟩ := genRun_out_key R hc hm
  generalize hMj : genCi R.g R.rd c = Mj at hrec hlv hdl hRun hkey hm ⊢
  obtain ⟨caps, hfC⟩ := hrec.hfind
  have hfCm : (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (D.member mm) =
      some (.indInfo cv caps) := by rw [hrec.hmem]; exact hfC
  obtain ⟨-, -, hRd, -, -⟩ := mC.lfp_ok _ hrec.hD
  obtain ⟨cv', caps', hf', hlpsD, -⟩ := hRd _ hrec.hmm
  rw [hfCm] at hf'
  obtain ⟨hcv, -⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  subst hcv
  have hul : Mj.lvls.length = D.lps.length := by rw [hlv, hlpsD]
  -- the key, at the formers' environment
  have hfI₁ := hfindI _ _ _ hfC
  obtain ⟨tyC, hfam₁, hsp₁⟩ := familyKeyCheck_inv hfI₁ hkey
  have hr : Res env₁ cv.type := (hS₁.wf.consts _ (ConLeche.Env.find?_mem hfI₁)).2.2.1
  have hfamC : ConLeche.familyTelescope ops
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) cv caps = .ok tyC :=
    (familyTelescope_ext hx caps hr).trans hfam₁
  have hRT : Res env₁ (tyC.instantiateLevelParams cv.levelParams Mj.lvls) :=
    res_inst _ _ (familyTelescope_res hx₁ hr hfam₁)
  -- the key's parameters: over the canonical parameters, resolving at the formers' environment
  have hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hms
    have hb : blkMem p₁ c' = p₁.members[c'] :=
      Option.some.inj ((blkMem_getElem? hc').symm.trans (List.getElem?_eq_getElem hc'))
    rw [← hb]
    exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc').2.1
      (blockFormer_facts hInd hAt hlps hc').2.2.1 0
  have hleaves := ConLeche.genRun_out_leaves R hT hRun hm
  obtain ⟨cv0, rest, h0, hop, -, -⟩ := ConLeche.genRun_ctx R
  have hcv0 : cv0 = (blkMem p₁ 0).cvT := by
    simp only [ConLeche.BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h0
    obtain ⟨ms, hms, rfl⟩ := h0
    simp only [blkMem]
    cases hmb : p₁.members with
    | nil => rw [hmb] at hms; exact nomatch hms
    | cons a as => rw [hmb] at hms; simp at hms; subst hms; rfl
  have hR0 : Res env₁ cv0.type := by
    rw [hcv0]
    refine Expr.constsResolve_of_find (fun n hn => ?_) (blockFormer_facts hInd hAt hlps R.hk).1
    cases hc' : p₁.memberNames.contains n with
    | true =>
      obtain ⟨c', -, hf, -⟩ := blockInds_find_member hInd hAt
        (by obtain ⟨-, -, -, hnm, -, -⟩ := blockInds_keeps hInd; rw [hnm]; exact hnd) hc'
      rw [hf]; rfl
    | false => rw [blockInds_find_off hInd hAt hc']; exact hn
  have hparR : ∀ x ∈ R.ctx.params, Res env₁ x := res_openPisAtFvars_fvs _ 0 hR0 hop
  have hdsR : ∀ a ∈ Mj.ds, Res env₁ a := ConLeche.OpsW.spine_res hsp₁ fun a ha l hl => by
    have := hparR _ (hleaves a ha l hl)
    simpa [Res, Expr.constsResolve] using this
  -- the key, at the constructors' model
  have certsC := hoffC.sub hx hRT hdsR hsp₁ ψ
  obtain ⟨-, hcl, hbcl, hST, hsem⟩ := familyInst mC hoffC hrec.hD hrec.hmm hfCm hfamC hul ψ
  -- the leaves of the key's parameters: the prefix's first binders
  obtain ⟨slotBs, hpreEq⟩ := ClassGen.pre_params hg
  obtain ⟨hplen, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hxl : xs.length = R.g.pre.length := by simpa using hfit.length_eq
  have hpl : R.g.params.length = p₁.nP := hg.params_len
  have hnP : R.g.nP = p₁.nP := rfl
  have hleaf : ∀ a ∈ Mj.ds, ∀ l ∈ a.fvarLeaves, l.1 < p₁.nP ∧
      R.g.pre.getD l.1 default = l.2 ∧ ConLeche.ScB l.1 l.2 := by
    intro a ha l hl
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (hleaves a ha l hl)
    replace hi : R.g.params[i]? = some (Expr.fvar l.1 l.2) := hi
    obtain ⟨ty, he, hty⟩ := hg.params i _ hi
    obtain ⟨rfl, rfl⟩ : l.1 = i ∧ l.2 = ty := by injection he with e1 e2; exact ⟨e1, e2⟩
    have hil : l.1 < R.g.params.length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨by omega, ?_, hty⟩
    rw [hpreEq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hil),
      List.getElem?_map, hi]
    rfl
  have hFv : ∀ a ∈ Mj.ds, FvarsOk mC.M ψ (setFs σ₀ 0 xs) a := fun a ha l hl => by
    obtain ⟨hi, hget, -⟩ := hleaf a ha l hl
    have hip : l.1 < R.g.pre.length := by omega
    refine ⟨?_, ?_⟩
    · have hmem := FitsS_openTele_mem ρ₀ R.g.pre (fun k b hb => by
          have := (hpreS k b hb).1.fvarsBelow; simpa using this) hfit l.1
        (xs.getD l.1 empty) (R.g.pre.getD l.1 default)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip]; rfl)
      have hv : setFs σ₀ 0 xs l.1 = xs.getD l.1 empty := by
        have := setFs_at xs (σ := σ₀) (i := 0) (k := l.1) (by omega)
        rwa [Nat.zero_add] at this
      rw [hv, ← hget]; exact hmem
    · rw [← hget]; exact genRun_preWD R mC hoffC hg hc ψ hfit hip
  have hdsS : ∀ a ∈ Mj.ds, ConLeche.ScB p₁.nP a := fun a ha => by
    have := hg.ds (genClsOf R.rd c) a (by rw [← hMj] at ha; exact ha)
    exact this
  have hnl : (tyC.instantiateLevelParams cv.levelParams Mj.lvls).fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame p₁.nP (tyC.instantiateLevelParams cv.levelParams Mj.lvls) :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  -- the certificates on values, at the prefix
  obtain ⟨hdsWD, hpeel⟩ := certsC hfrT
    (fun a ha => ⟨(hdsS a ha).1, (hdsS a ha).2, fun l hl => (hleaf a ha l hl).2.2.2⟩)
    (setFs σ₀ 0 xs) (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil) hFv
    (hsem (setFs σ₀ 0 xs) ρ₀).1.1
  have hstrip : ((tyC.instantiateLevelParams cv.levelParams Mj.lvls).stripPis
      Mj.ds.length).isSome = true :=
    Rules.stripPis_mono (SortTele.stripPis _ _ hST) (by omega)
  have hfitT := Rules.fitsS_of_peelFit Mj.ds (fun a ha => (hdsS a ha).2) hstrip hpeel
  rw [Sem.evalTele_fvar_irrel (setFs σ₀ 0 xs) σ₀ _ ρ₀ hcl] at hfitT
  refine ⟨cv, caps, tyC, hfC, hfamC, ?_, ?_, hdsWD⟩
  · exact teleTy_of_WD _ hstrip (hsem σ₀ ρ₀).1.1
  · rw [prefixVal_eq_setFs]; exact hfitT

end ClassFam

end ConLeche.Model
