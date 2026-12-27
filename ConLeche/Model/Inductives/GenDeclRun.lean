module

public import ConLeche.Verify.Inductives.OpsW
public import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.Deep
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenCallKit
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Inductives.GenExtraRows
import ConLeche.Verify.InstLevels

public section

/-!
# The declared constructors' readings at a run (Gen bulk phase 2, sub-lane G5)

`genRun_decl` — `GenStageInputs.decl` (`GenRecStageRun.lean`): every class's `j`-th declared
constructor reads as its clause (`GenDecl`, `genDeclS_of`), with every syntactic input of
`genDeclS_of` from the run (`GenRecRun.ctor_decl`: `ClassCtorRun.hD`), the clause records
(`LfpCtorReads`/`LfpCaps` of the class's datum, `TgtOutCls.ctor_at`), the block's links
(`GenBlockLink`, `GenOutLink`, `GenMemCtors`) and the environment's well-formedness; the
result indices' reading (`GenDeclRes`) stays the block install's.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv)

universe w

variable {V : Type w} [SetTheory V]
set_option linter.unusedSectionVars false
variable {ops : ConLeche.CheckerOps ConLeche.CheckM} [hWO : ConLeche.OpsW ops]
variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- A recorded clause's constructor `j` of member `t`: stored at the clause's parameter and
field counts, with its binders. -/
theorem lfp_ctor_stored {env : Env} {m : EnvModel V env} {D : LfpDatum V} (hD : D ∈ m.lfpBlocks)
    {t j : Nat} (ht : t < D.k) (hj : j < D.nctors t) :
    ∃ cv iT, env.find? (D.ctorName t j) = some (.ctorInfo cv D.nP (D.nF t j) iT) ∧
      (cv.type.stripPis (D.nP + D.nF t j)).isSome = true := by
  obtain ⟨-, -, -, ⟨-, hrdC⟩, ⟨-, hcC⟩, -⟩ := m.lfp_ok D hD
  obtain ⟨cv, iT, hf, -⟩ := hrdC t ht j hj
  obtain ⟨cv', nPc, nF, iT', hf', bs, es, hs⟩ := hcC t ht j hj
  rw [hf] at hf'
  obtain ⟨rfl, rfl, rfl, -⟩ : cv = cv' ∧ D.nP = nPc ∧ D.nF t j = nF ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  exact ⟨cv, iT, hf, by rw [hs]; rfl⟩

/-- **`GenStageInputs.decl` at a run**: every class's declared constructors read as the
clause's, from the run, the records, the links and `GenDeclRes`. -/
theorem genRun_decl
    (R : GenRecRun ops (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLink mC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hres : ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclRes mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j) :
    ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j := by
  intro ψ c hc j hj
  -- the generator's constructor and the major's
  have hjg := genRun_nCtS R mC hM O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]
    rfl
  obtain ⟨ctor, hctor, hcv, hnF, hD0⟩ := R.ctor_decl hx
  have hdc : ∀ a ∈ (genCi R.g R.rd c).ds, a.looseBVarsBounded 0 = true :=
    fun a ha => (hg.ds (genClsOf R.rd c) a ha).2
  simp only [TgtCls.nCt] at hj
  cases hm : (genCi R.g R.rd c).member with
  | some t =>
    have hs' : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs'
    have hmt : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c = t := by
      rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨ht, -, hlv, hds, -⟩ := L.mem c hc t hm
    have hjD : j < DB.nctors t := by rw [h1, hmt] at hj; exact hj
    obtain ⟨cv, iT, hf, hs⟩ := lfp_ctor_stored L.hD ht hjD
    obtain ⟨hnm, nP', iT', hf'⟩ := (hM c hc t hm).2 j ctor hctor
    rw [hnm] at hf
    rw [hf] at hf'
    obtain ⟨rfl, -, hnF', -⟩ : cv = ctor.1 ∧ DB.nP = nP' ∧ DB.nF t j = ctor.2 ∧ iT = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 = ctor.1.type := by
      simp [ConLeche.targetCtorAt, hm]
    refine genDeclS_of (C := genCls mC.M ψ R.g R.rd DB Dc mc cvc) (T0 := ctor.1.type)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h1]; exact L.hD
    · rw [h1, hmt]; exact ht
    · simp only [TgtCls.nCt]; rw [h1, hmt]; exact hjD
    · rw [h1, hmt, hnm]; exact hf
    · rw [h1, hmt]; exact hs
    · rw [h2, h1]; exact declared_lev_member mC.M ψ DB.nP ctor.1.type
    · rw [h1, hmt]; exact hs
    · rw [h1, hds, hg.params_len, L.nP]
    · rw [← hT0]; exact hD0
    · rw [h1, hmt, hnF, hnF']
    · rw [h1, hmt, hcv, hnm]
    · rw [h1, h2, hlv, List.map_map]; rfl
    · exact (genClsReadS_member (Dc := Dc) (mc := mc) (cvc := cvc) (ψ := ψ) hg L hc hm).ps_eq
    · have := hres ψ c hc j (by simp only [TgtCls.nCt]; rw [h1, hmt]; exact hjD)
      exact this
  | none =>
    obtain ⟨hrec, hul, hlen, hidx, hids⟩ := O c hc hm
    obtain ⟨h1, h2, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    obtain ⟨hjD, ⟨iT, hf⟩, hnPc, hnF', hlpC, hlpI⟩ := hrec.ctor_at hctor
    obtain ⟨cv0, iT0, hf0, hs0⟩ := lfp_ctor_stored hrec.hD hrec.hmm hjD
    rw [hf] at hf0
    obtain ⟨rfl, -⟩ : ctor.1 = cv0 ∧ iT = iT0 := by
      injection hf0 with h; injection h with h1 h2 h3 h4; exact ⟨h1, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 =
        ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls := by
      simp [ConLeche.targetCtorAt, hm]
    have hwf := mC.wf.consts _ (ConLeche.Env.find?_mem hf)
    have hdef : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwf.2.1
    have hul' : (genCi R.g R.rd c).lvls.length = ctor.1.levelParams.length := by
      rw [hul, hlpI, hlpC]
    have hψ : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c = Level.assign ctor.1.levelParams
        ((genCi R.g R.rd c).lvls.map (Level.eval ψ)) := by
      rw [h2, hlpI, ← hlpC]; rfl
    have hname := ConLeche.Env.find?_name hf
    refine genDeclS_of (C := genCls mC.M ψ R.g R.rd DB Dc mc cvc)
      (T0 := ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h1]; exact hrec.hD
    · rw [h1, h3]; exact hrec.hmm
    · simp only [TgtCls.nCt]; rw [h1, h3]; exact hjD
    · rw [h1, h3, ← hnPc, ← hnF']; exact hf
    · rw [h1, h3]; exact hs0
    · rw [hψ, h1]; exact declared_lev_out mC.M ψ (Dc c).nP hul' hdef
    · rw [h1, h3]; exact stripPis_instLevels _ _ _ hs0
    · rw [h1]; exact hlen
    · rw [← hT0]; exact hD0
    · rw [h1, h3, hnF, hnF']
    · rw [h1, h3, hcv]; exact hname
    · rw [h1, hψ, ← hlpC]
      exact (map_assign_self (by rw [hlpC, ← hlpI]; exact hrec.hnd)
        (by simp [hul'])).symm
    · exact (genClsReadS_out (DB := DB) (ψ := ψ) hm hrec hul hlen hidx (hids ψ)).ps_eq
    · have := hres ψ c hc j (by simp only [TgtCls.nCt]; rw [h1, h3]; exact hjD)
      exact this

/-! ## The declared result indices from the block's records -/

section ResIdx

/-- A constant-headed spine. -/
@[expose] def ConstHead (e : Expr) : Prop := ∃ I us, e.getAppFn = .const I us

theorem constHead_app {f a : Expr} (h : ConstHead (.app f a)) : ConstHead f := h

/-- **Instantiation at a constant-headed spine acts on its arguments.** -/
theorem getAppArgs_instantiate1_const (v : Expr) :
    ∀ (e : Expr) (k : Nat), ConstHead e →
      ConstHead (e.instantiate1 v k) ∧
        (e.instantiate1 v k).getAppArgs = e.getAppArgs.map (·.instantiate1 v k)
  | .app f a, k, h => by
    obtain ⟨h1, h2⟩ := getAppArgs_instantiate1_const v f k (constHead_app h)
    refine ⟨h1, ?_⟩
    simp only [Expr.instantiate1, Expr.getAppArgs, h2, List.map_append, List.map_cons,
      List.map_nil]
  | .const n us, k, _ => ⟨⟨n, us, rfl⟩, rfl⟩
  | .bvar _, _, ⟨_, _, h⟩ | .fvar _ _, _, ⟨_, _, h⟩ | .sort _, _, ⟨_, _, h⟩
  | .lam _ _, _, ⟨_, _, h⟩ | .forallE _ _, _, ⟨_, _, h⟩ | .letE _ _ _, _, ⟨_, _, h⟩
  | .lit _, _, ⟨_, _, h⟩ | .proj _ _ _, _, ⟨_, _, h⟩ => by simp [Expr.getAppFn] at h

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The arguments of an opened telescope's constant-headed body, read at the binders'
values, are the telescope body's arguments under them** (`openTele_openPisAtFvars`'s body
clause, argument by argument). -/
theorem getAppArgs_openPisAtFvars (ρ : ConLeche.BVarIdx → V) :
    ∀ (n : Nat) {ty : Expr} {d : Nat} {fvs : List Expr} {body : Expr} (σ : Nat → V),
      ConLeche.openPisAtFvars n ty d = some (fvs, body) → Expr.fvarsBelow d ty →
      ConstHead (piBody n ty) →
      ConstHead body ∧ ∀ as : List V, as.length = n →
        body.getAppArgs.map (eval M φ (setFs σ d as) ρ) =
          (piBody n ty).getAppArgs.map (eval M φ σ (pushList as ρ))
  | 0, ty, d, fvs, body, σ, h, _, hc => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hc, fun as has => ?_⟩
    rw [List.length_eq_zero_iff.mp has]; rfl
  | n + 1, .forallE dom b, d, fvs, body, σ, h, hb, hc => by
    simp only [ConLeche.openPisAtFvars] at h
    cases hrec : ConLeche.openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; exact nomatch h
    | some p =>
      obtain ⟨fvs', e⟩ := p
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := stripPis_isSome_of_inst_fvar n b 0 (stripPis_isSome_of_openPisAtFvars n hrec)
      have hpb : piBody n (b.instantiate1 (.fvar d dom)) =
          (piBody n b).instantiate1 (.fvar d dom) (0 + n) := ConLeche.Sem.piBody_instantiate1 n b 0 hs
      have hcb : ConstHead (piBody n b) := hc
      obtain ⟨hci, hargs⟩ := getAppArgs_instantiate1_const (.fvar d dom) (piBody n b) (0 + n) hcb
      have hb' : Expr.fvarsBelow (d + 1) (b.instantiate1 (.fvar d dom)) :=
        Expr.fvarsBelow_instantiate1 0 hb.2
      have ih := fun x => getAppArgs_openPisAtFvars ρ n (setF σ d x) hrec hb' (hpb ▸ hci)
      refine ⟨(ih empty).1, fun as has => ?_⟩
      obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
        cases as with
        | nil => simp at has
        | cons a as' => exact ⟨a, as', rfl⟩
      have hl : as'.length = n := by simpa using has
      rw [setFs_cons, (ih a).2 as' hl, hpb, hargs, List.map_map]
      show _ = (piBody n b).getAppArgs.map (eval M φ σ (pushList as' (push a ρ)))
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp_apply]
      rw [eval_instantiate1 rfl e (0 + n) (pushList as' ρ), eval_fvar, setF_same,
        Nat.zero_add, ← hl, ← Nat.zero_add as'.length, ← pushList_instE, instE_zero]
      exact eval_congr_σ (fun l hl' => setF_lt a hl') _
        (Expr.fvarsBelow_getAppArgs _ (fvarsBelow_piBodyE n hb.2) e he)
  | _ + 1, .bvar _, _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, _, _, h, _, _ | _ + 1, .lam _ _, _, _, _, _, h, _, _
  | _ + 1, .letE _ _ _, _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, h, _, _ => by simp [ConLeche.openPisAtFvars] at h

/-- **A telescope instantiated at closed parameters**: past `k` more binders, its
constant-headed body's arguments under values `fs` are the original body's under the
parameters' values and `fs`. -/
theorem getAppArgs_instPisWith (σ : Nat → V) :
    ∀ (ds : List Expr) {T ty : Expr} (k : Nat), ConLeche.instPisWith ds T = some ty →
      (∀ a ∈ ds, a.looseBVarsBounded 0 = true) →
      (T.stripPis (ds.length + k)).isSome = true → ConstHead (piBody (ds.length + k) T) →
      ConstHead (piBody k ty) ∧ ∀ (ρ : ConLeche.BVarIdx → V) (fs : List V), fs.length = k →
        (piBody k ty).getAppArgs.map (eval M φ σ (pushList fs ρ)) =
          (piBody (ds.length + k) T).getAppArgs.map
            (eval M φ σ (pushList fs (pushList (ds.map (eval M φ σ ρ)) ρ)))
  | [], T, ty, k, h, _, _, hc => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hc, fun ρ fs _ => by simp [pushList]⟩
  | a :: as, .forallE A body, ty, k, h, hd, hs, hc => by
    simp only [ConLeche.instPisWith] at h
    have ha := hd a (List.mem_cons_self ..)
    have hs' : (body.stripPis (as.length + k)).isSome = true := by
      simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega,
        Expr.stripPis, Option.isSome_map] at hs
      exact hs
    have hpb : piBody (as.length + k) (body.instantiate1 a) =
        (piBody (as.length + k) body).instantiate1 a (0 + (as.length + k)) :=
      ConLeche.Sem.piBody_instantiate1 (as.length + k) body 0 hs'
    have hcb : ConstHead (piBody (as.length + k) body) := by
      have : piBody ((a :: as).length + k) (.forallE A body) = piBody (as.length + k) body := by
        simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega]; rfl
      rw [← this]; exact hc
    obtain ⟨hci, hargs⟩ := getAppArgs_instantiate1_const a _ (0 + (as.length + k)) hcb
    have ih := getAppArgs_instPisWith σ as k h (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (ConLeche.Expr.stripPis_instantiate1_isSome (v := a) _ 0 hs') (hpb ▸ hci)
    refine ⟨ih.1, fun ρ fs hfs => ?_⟩
    rw [ih.2 ρ fs hfs, hpb, hargs, List.map_map]
    have hpe : piBody ((a :: as).length + k) (.forallE A body) = piBody (as.length + k) body := by
      simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega]; rfl
    rw [hpe]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, List.map_cons]
    rw [eval_instantiate1 ha e (0 + (as.length + k)), Nat.zero_add,
      eval_closed ha _ ρ]
    have hlen : (as.map (eval M φ σ ρ)).length = as.length := List.length_map _
    rw [show as.length + k = 0 + (as.map (eval M φ σ ρ)).length + fs.length by omega,
      ← pushList_instE, ← pushList_instE, instE_zero]
    rfl
  | _ :: _, .bvar _, _, _, h, _, _, _ | _ :: _, .fvar _ _, _, _, h, _, _, _
  | _ :: _, .sort _, _, _, h, _, _, _ | _ :: _, .const _ _, _, _, h, _, _, _
  | _ :: _, .app _ _, _, _, h, _, _, _ | _ :: _, .lam _ _, _, _, h, _, _, _
  | _ :: _, .letE _ _ _, _, _, h, _, _, _ | _ :: _, .lit _, _, _, h, _, _, _
  | _ :: _, .proj _ _ _, _, _, h, _, _, _ => by simp [ConLeche.instPisWith] at h

end ResIdx

section ResIdxRun

theorem alpd_getAppArgs {ps : List Name} :
    ∀ (e : Expr), e.allLevelParamsDefined ps = true →
      ∀ a ∈ e.getAppArgs, a.allLevelParamsDefined ps = true
  | .app f a, h, b, hb => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact alpd_getAppArgs f h.1 b hb
    · exact h.2
  | .bvar _, _, _, hb | .fvar _ _, _, _, hb | .sort _, _, _, hb | .const _ _, _, _, hb
  | .lam _ _, _, _, hb | .forallE _ _, _, _, hb | .letE _ _ _, _, _, hb | .lit _, _, _, hb
  | .proj _ _ _, _, _, hb => by simp [Expr.getAppArgs] at hb

variable {env : Env} {m : EnvModel V env} {ψ : Name → Nat} {g : ClassGen} {rd : ClassRead}
  {C : TgtCls V} {c j : Nat}

/-- **`GenDeclRes` from the block install's `LfpResIdx`**: the declared type `x.tyD =
instPisWith ds T0`, opened at the rule prefix, has as its conclusion's index arguments the
stored constructor type's (`getAppArgs_openPisAtFvars`, `getAppArgs_instPisWith`, the levels
`hlevA`), read at the class's parameters and the fields. -/
theorem genDeclResS_of (hmk : C.m c < (C.D c).k) (hj : j < C.nCt c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? ((C.D c).ctorName (C.m c) j) =
      some (.ctorInfo cv (C.D c).nP ((C.D c).nF (C.m c) j) iT))
    {T0 : Expr} (hs0 : (T0.stripPis ((C.D c).nP + (C.D c).nF (C.m c) j)).isSome = true)
    (hc0 : ConstHead (piBody ((C.D c).nP + (C.D c).nF (C.m c) j) T0))
    (hlevA : ∀ (σ : Nat → V) (ρ : ConLeche.BVarIdx → V),
      (piBody ((C.D c).nP + (C.D c).nF (C.m c) j) T0).getAppArgs.map (eval m.M ψ σ ρ) =
        (piBody ((C.D c).nP + (C.D c).nF (C.m c) j) cv.type).getAppArgs.map
          (eval m.M (C.ψ c) σ ρ))
    (hdc : ∀ a ∈ (genCi g rd c).ds, a.looseBVarsBounded 0 = true)
    (hdl : (genCi g rd c).ds.length = (C.D c).nP)
    (hD0 : ConLeche.instPisWith (genCi g rd c).ds T0 = some (genCtorAt g rd c j).tyD)
    (hnF : (genCtorAt g rd c j).nF = (C.D c).nF (C.m c) j)
    (htyB : Expr.fvarsBelow g.pre.length (genCtorAt g rd c j).tyD)
    (hps : ∀ xs : List V, xs.length = g.pre.length →
      C.ps c xs = (genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀))
    (hnpc : (genCi g rd c).nPc = (C.D c).nP)
    (hres : LfpResIdx env m.M (C.D c)) : GenDeclRes m ψ g rd C c j := by
  intro fvs res hop xs hxl hl fs hfs
  have hfl : fs.length = (C.D c).nF (C.m c) j := hfs.length_eq
  obtain ⟨hcK, hK⟩ := getAppArgs_instPisWith (M := m.M) (φ := ψ) (setFs σ₀ 0 xs)
    (genCi g rd c).ds ((C.D c).nF (C.m c) j) hD0 hdc (by rw [hdl]; exact hs0)
    (by rw [hdl]; exact hc0)
  rw [← hnF] at hcK
  obtain ⟨-, hB⟩ := getAppArgs_openPisAtFvars (M := m.M) (φ := ψ) ρ₀ (genCtorAt g rd c j).nF
    (setFs σ₀ 0 xs) hop htyB hcK
  have hσ : setFs σ₀ 0 (xs ++ fs) = setFs (setFs σ₀ 0 xs) g.pre.length fs := by
    rw [setFs_append, Nat.zero_add, hxl]
  have hjD : j < (C.D c).nctors (C.m c) := hj
  rw [List.map_drop, hσ, hB fs (by rw [hfl, hnF]), hnF, hK ρ₀ fs hfl, ← hps xs hxl, hdl,
    hlevA, piBody_add, ← List.map_drop, hnpc]
  rw [← hres (C.m c) hmk j hjD cv iT hf (C.ψ c) (C.ps c xs) fs hl.2 hfs]
  have hfv : cv.type.hasFvar = false := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).1
  refine List.map_congr_left fun a ha => eval_fvar_irrel (hasFvar_getAppArgs _
    (hasFvar_piBody _ (hasFvar_piBody _ hfv)) a (List.mem_of_mem_drop ha)) _ _ _

end ResIdxRun

/-- A recorded clause's stored constructor type concludes in a constant-headed spine. -/
theorem lfp_ctor_head {env : Env} {m : EnvModel V env} {D : LfpDatum V} (hD : D ∈ m.lfpBlocks)
    {t j : Nat} (ht : t < D.k) (hj : j < D.nctors t) {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName t j) = some (.ctorInfo cv D.nP (D.nF t j) iT)) :
    ConstHead (piBody (D.nP + D.nF t j) cv.type) := by
  obtain ⟨-, -, -, -, ⟨-, hcC⟩, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', nPc, nF, iT', hf', bs, es, hs⟩ := hcC t ht j hj
  rw [hf] at hf'
  obtain ⟨rfl, rfl, rfl, -⟩ : cv = cv' ∧ D.nP = nPc ∧ D.nF t j = nF ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  rw [piBody_of_stripPis _ _ hs]
  exact ⟨_, _, by rw [Expr.getAppFn_mkAppN]; rfl⟩

/-- **The declared result indices at a run** (`GenDeclRes` at every class), from the block
install's `LfpResIdx` at every recorded block and the classes' parameter counts. -/
theorem genRun_declRes
    (R : GenRecRun ops (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLink mC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hlres : ∀ D ∈ mC.lfpBlocks, LfpResIdx envC mC.M D)
    (hnpc : ∀ c, c < out.length → (genCi R.g R.rd c).nPc = (genCi R.g R.rd c).ds.length) :
    ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDeclRes mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j := by
  intro ψ c hc j hj
  have hjg := genRun_nCtS R mC hM O ψ c hc j hj
  have hx : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j) := by
    rw [genCtorAt, List.getD_eq_getElem?_getD (l := R.g.ctors.getD (genClsOf R.rd c) []),
      List.getElem?_eq_getElem hjg]
    rfl
  have hxm : genCtorAt R.g R.rd c j ∈ R.g.ctors.getD (genClsOf R.rd c) [] :=
    List.mem_of_getElem? hx
  obtain ⟨ctor, hctor, hcv, hnF, hD0⟩ := R.ctor_decl hx
  have hdc : ∀ a ∈ (genCi R.g R.rd c).ds, a.looseBVarsBounded 0 = true :=
    fun a ha => (hg.ds (genClsOf R.rd c) a ha).2
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have htyB : Expr.fvarsBelow R.g.pre.length (genCtorAt R.g R.rd c j).tyD :=
    Expr.fvarsBelow_mono (by omega) (hg.tyD (genClsOf R.rd c) _ hxm).1.fvarsBelow
  simp only [TgtCls.nCt] at hj
  cases hm : (genCi R.g R.rd c).member with
  | some t =>
    have hs' : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs'
    have hmt : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c = t := by
      rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨ht, -, -, hds, -⟩ := L.mem c hc t hm
    have hjD : j < DB.nctors t := by rw [h1, hmt] at hj; exact hj
    obtain ⟨cv, iT, hf, hs⟩ := lfp_ctor_stored L.hD ht hjD
    obtain ⟨hnm, nP', iT', hf'⟩ := (hM c hc t hm).2 j ctor hctor
    have hf0 := hf
    rw [hnm] at hf0
    rw [hf0] at hf'
    obtain ⟨rfl, -, hnF', -⟩ : cv = ctor.1 ∧ DB.nP = nP' ∧ DB.nF t j = ctor.2 ∧ iT = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 = ctor.1.type := by
      simp [ConLeche.targetCtorAt, hm]
    have hdl : (genCi R.g R.rd c).ds.length = DB.nP := by rw [hds, hg.params_len, L.nP]
    refine genDeclResS_of (C := genCls mC.M ψ R.g R.rd DB Dc mc cvc) (T0 := ctor.1.type)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ htyB ?_ ?_ ?_
    · rw [h1, hmt]; exact ht
    · simp only [TgtCls.nCt]; rw [h1, hmt]; exact hjD
    · rw [h1, hmt]; exact hf
    · rw [h1, hmt]; exact hs
    · rw [h1, hmt]; exact lfp_ctor_head L.hD ht hjD hf
    · intro σ ρ; rw [h2]
    · rw [h1]; exact hdl
    · rw [← hT0]; exact hD0
    · rw [h1, hmt, hnF, hnF']
    · exact (genClsReadS_member (Dc := Dc) (mc := mc) (cvc := cvc) (ψ := ψ) hg L hc hm).ps_eq
    · rw [h1, hnpc c hc, hdl]
    · rw [h1]; exact hlres DB L.hD
  | none =>
    obtain ⟨hrec, hul, hlen, hidx, hids⟩ := O c hc hm
    obtain ⟨h1, h2, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    obtain ⟨hjD, ⟨iT, hf⟩, hnPc, hnF', hlpC, hlpI⟩ := hrec.ctor_at hctor
    rw [hnPc, hnF'] at hf
    obtain ⟨cv0, iT0, hf0, hs0⟩ := lfp_ctor_stored hrec.hD hrec.hmm hjD
    rw [hf] at hf0
    obtain ⟨rfl, -⟩ : ctor.1 = cv0 ∧ iT = iT0 := by
      injection hf0 with h; injection h with h1 h2 h3 h4; exact ⟨h1, h4⟩
    have hT0 : ConLeche.targetCtorAt (genCi R.g R.rd c) ctor.1 =
        ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls := by
      simp [ConLeche.targetCtorAt, hm]
    have hwf := mC.wf.consts _ (ConLeche.Env.find?_mem hf)
    have hdef : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwf.2.1
    have hul' : (genCi R.g R.rd c).lvls.length = ctor.1.levelParams.length := by
      rw [hul, hlpI, hlpC]
    have hψ : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c = Level.assign ctor.1.levelParams
        ((genCi R.g R.rd c).lvls.map (Level.eval ψ)) := by
      rw [h2, hlpI, ← hlpC]; rfl
    have hhd := lfp_ctor_head hrec.hD hrec.hmm hjD hf
    refine genDeclResS_of (C := genCls mC.M ψ R.g R.rd DB Dc mc cvc)
      (T0 := ctor.1.type.instantiateLevelParams ctor.1.levelParams (genCi R.g R.rd c).lvls)
      (cv := ctor.1) (iT := iT) ?_ ?_ ?_ ?_ ?_ ?_ hdc ?_ ?_ ?_ htyB ?_ ?_ ?_
    · rw [h1, h3]; exact hrec.hmm
    · simp only [TgtCls.nCt]; rw [h1, h3]; exact hjD
    · rw [h1, h3]; exact hf
    · rw [h1, h3]; exact stripPis_instLevels _ _ _ hs0
    · rw [h1, h3, piBody_instLevels]
      obtain ⟨I, us, hI⟩ := hhd
      exact ⟨I, _, by rw [ConLeche.Expr.getAppFn_instantiateLevelParams, hI]; rfl⟩
    · intro σ ρ
      rw [hψ, h1, h3, piBody_instLevels, ConLeche.Expr.getAppArgs_instantiateLevelParams, List.map_map]
      refine List.map_congr_left fun e he => ?_
      exact eval_instLevels_assign hul' (alpd_getAppArgs _
        (piBody_allLevelParamsDefined _ hdef) e he) ρ
    · rw [h1]; exact hlen
    · rw [← hT0]; exact hD0
    · rw [h1, h3, hnF, hnF']
    · exact (genClsReadS_out (DB := DB) (ψ := ψ) hm hrec hul hlen hidx (hids ψ)).ps_eq
    · rw [h1, hnpc c hc, hlen]
    · rw [h1]; exact hlres (Dc c) hrec.hD

/-- **`GenStageInputs.decl` at a run, with the result indices from the block install's
`LfpResIdx`.** -/
theorem genRun_decl_lfp
    (R : GenRecRun ops (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLink mC R.g R.rd out.length DB)
    (O : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hlres : ∀ D ∈ mC.lfpBlocks, LfpResIdx envC mC.M D)
    (hnpc : ∀ c, c < out.length → (genCi R.g R.rd c).nPc = (genCi R.g R.rd c).ds.length) :
    ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j :=
  genRun_decl R mC hg L O hM (genRun_declRes R mC hg L O hM hlres hnpc)

/-! ## The `ih` index counts -/

set_option maxHeartbeats 1600000 in
-- the stored type opened twice (to the minor slot, then to the `ih` binder), the binder's
-- motive application inverted: one long syntactic chain
/-- **`GenStageInputs.idxLen` at a run**: the generator counted them (`ClassGen.ihParts`). -/
theorem genRun_idxLen
    (R : GenRecRun ops (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hwf : ConLeche.EnvWF envC) (hg : ConLeche.ClassGenScoped R.g) (hnd : GenCtorNames R.g) :
    ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
    ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
    ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
      R.g.pre.length = some (fvs, res) →
    ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
    R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
    idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx := by
  intro c hc j hj q hq fvs ws bs idx res hop hws hparts
  generalize hxdef : genCtorAt R.g R.rd c j = x at hq hop hws hparts
  -- the stored type and the rule
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, ho, hT, -, -, hok, hrules⟩ := R.out_at hc
  have hgc : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  rw [hgc] at hj
  have hxe : x = (R.g.ctors.getD cls [])[j] := by
    rw [← hxdef, genCtorAt, hgc, List.getD_eq_getElem?_getD (l := R.g.ctors.getD cls []),
      List.getElem?_eq_getElem hj, Option.getD_some]
  obtain ⟨-, hall⟩ := ConLeche.classRulesOk_run hrules
  obtain ⟨gen, -, -, hgen, -⟩ := hall j _ (List.getElem?_eq_getElem hj)
  rw [← hxe] at hgen
  obtain ⟨s, _fvs0, _res0, _ws0, _ihs0, hslot, -, -, -, -, -, hihsR⟩ := classGenRule_spec hgen
  -- the recursive field and its callee
  obtain ⟨l, hl, hql⟩ := List.getElem_of_mem hq
  have hqe : x.recs[l]? = some q := by rw [List.getElem?_eq_getElem hl, hql]
  obtain ⟨-, -, r, -, -, -, hr, -⟩ := hihsR l q hqe
  have hlG : R.cvGs.length ≤ R.rd.recCls.length :=
    Nat.le_of_eq (by rw [genRun_recCls_length R, (genRun_lengths R).2])
  obtain ⟨hrc, -⟩ := genRecIdx_spec hr hlG
  have hcal : genClsOf R.rd (genRecIdx R.rd q.2.1) = q.2.1 := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hrc]
  rw [genCi, hcal]
  obtain ⟨leaf, -, rfl, hln⟩ := ConLeche.ClassGen.ihParts_inv hparts
  rw [List.length_drop, hln, Nat.add_sub_cancel_left]

end ConLeche.Model
