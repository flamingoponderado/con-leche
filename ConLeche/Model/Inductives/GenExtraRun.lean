module

public import ConLeche.Verify.Inductives.OpsW
public import ConLeche.Model.OpsSound
public import ConLeche.Model.Inductives.GenRuleWdRun
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Deep
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.IndFrame
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.Inductives.NestCallSyn

public section

/-!
# The extra rows of a new rule, at the run (task NOTERM, L5 Gen bulk, phase 3)

`GenRuleIn` fields (`GenRecStageRun.lean`) discharged from the run:

* `genRun_pinDs` — the `pinDs` row: every parameter expression of a recursor's class is graded
  at every fitting prefix.  The stored recursor type is inferred at the constructors'
  environment (`classConstOk`); opened to its major domain (erasure-equal to
  `I lvls (ds ++ ifs)`), every argument of the domain is inferred
  at its depth (`TyLane.major`); a parameter expression names only the block's parameters,
  whose openers the prefix fit places (`FitsS_openTele_mem`) and the stored type's grading
  grades (`wdOpen_dom_at`); the inference's row grades it, erasure carries the
  grading to `d`, and the recursors' model agrees with the constructors' on it
  (`WD_congr_M_rnf`).

The kit: `erasedEq_mkAppN_args`, `frame_mkAppN_arg`, `leaves_mkAppN_arg`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead
  ClassCtor TargetMajor BlockShape NestState GenRecRun ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]
set_option linter.unusedSectionVars false
variable {ops : ConLeche.CheckerOps ConLeche.CheckM} [hWO : ConLeche.OpsW ops]

/-! ## 1. The kit -/

/-- An expression erasure-equal to an application spine is one, its arguments erasure-equal
one by one. -/
theorem erasedEq_mkAppN_args :
    ∀ (as : List Expr) {e f : Expr}, Expr.ErasedEq e (Expr.mkAppN f as) →
      ∃ f' as', e = Expr.mkAppN f' as' ∧ Expr.ErasedEq f' f ∧ as'.length = as.length ∧
        ∀ i, i < as.length → Expr.ErasedEq (as'.getD i default) (as.getD i default)
  | [], e, f, he => ⟨e, [], rfl, he, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: as, e, f, he => by
    obtain ⟨g, as', rfl, hg, hl, hargs⟩ := erasedEq_mkAppN_args as (f := .app f a) he
    match g, hg with
    | .app f' a', hg =>
      refine ⟨f', a' :: as', rfl, hg.1, by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => exact hg.2
      | succ i => exact hargs i (by simpa using hi)

/-- **A framed application spine frames its head and every argument.** -/
theorem frame_mkAppN_arg {d : Nat} :
    ∀ (as : List Expr) {f : Expr}, Frame d (Expr.mkAppN f as) →
      Frame d f ∧ ∀ i, i < as.length → Frame d (as.getD i default)
  | [], _, h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: as, f, h => by
    obtain ⟨hfa, hargs⟩ := frame_mkAppN_arg as (f := .app f a) h
    obtain ⟨hf, ha⟩ := Rules.Frame.app hfa
    refine ⟨hf, fun i hi => ?_⟩
    cases i with
    | zero => exact ha
    | succ i => exact hargs i (by simpa using hi)

/-- **Every leaf of an argument of a spine is a leaf of the spine.** -/
theorem leaves_mkAppN_arg :
    ∀ (as : List Expr) {f : Expr},
      (∀ l ∈ f.fvarLeaves, l ∈ (Expr.mkAppN f as).fvarLeaves) ∧
      ∀ i, i < as.length → ∀ l ∈ (as.getD i default).fvarLeaves,
        l ∈ (Expr.mkAppN f as).fvarLeaves
  | [], _ => ⟨fun _ h => h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: as, f => by
    obtain ⟨hfa, hargs⟩ := leaves_mkAppN_arg as (f := .app f a)
    refine ⟨fun l hl => hfa l (by simp only [Expr.fvarLeaves]; exact List.mem_append_left _ hl),
      fun i hi => ?_⟩
    cases i with
    | zero => intro l hl; exact hfa l (by simp only [Expr.fvarLeaves]; exact List.mem_append_right _ hl)
    | succ i => exact hargs i (by simpa using hi)

/-! ## 2. The class parameters' grading at the run -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

set_option maxHeartbeats 1600000 in
-- the run at one recursor unfolded, then the stored type's inference opened to its major
/-- **`GenRuleIn.pinDs` at a run**: every parameter expression of the recursor's class is
graded in the recursors' model at every fitting prefix: the classes' check typed it against the
class's family telescope (`hpin`, `genRun_classFamFit`). -/
theorem genRun_pinDs
    (R : GenRecRun ops (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OpsAt ops envC mC.M) (hg : ClassGenScoped R.g)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (hpin : ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
      ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
        ∀ d ∈ (genCi R.g R.rd c).ds, WellDenoted mC.M ψ (setFs σ₀ 0 xs) ρ₀ d)
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules)) :
    (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default).member = none →
    GenPinDs (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
        hS out pp) φ cv rP
      (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default) := by
  intro hmo
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, -, -⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hmo ⊢
  obtain ⟨-, -, -, hTf, hlpd, hres, -⟩ := ConLeche.classConstOk_inv hok0
  have hrP : pp.rulePrefixAt c = R.g.pre.length := (R.prefix_eq hg hc).1
  have hag : AgreeOn envC mC.M (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC) hS out pp) := agreeOn_recConsM (genRun_names_fresh R)
  -- the stored type, its shape
  have hgty' : ConLeche.classGenRecTy R.g (R.rd.recCls.getD c 0) = some t.1.type := by rw [hty]; exact hgty
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hmot0 : R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ (R.rd.recCls.getD c 0)).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  obtain ⟨ifs, maj, hmaj, hifl, hTeq, hnds, hbody⟩ := ConLeche.classGenRecTy_spec hg hgty'
  have hok := closeOk_classGenRecTy hg hmaj hmot0
  obtain ⟨tyM, bodyM, -, -, hmajE⟩ := ConLeche.ClassGen.major_inv hmaj
  have hpreR := genRun_pre_rnf R hc
  -- the point of view of a use
  intro us hus zs hzl hzfit d hd
  -- the level assignment of the use, the claims there
  generalize hψ : Level.assign t.1.levelParams (lv φ us) = ψ
  -- the prefix fit at the constructors' model
  have hzl' : zs.length = R.g.pre.length := by rw [hzl, hrP]
  have hok' : CloseOk ConLeche.closeTelescope 0 (R.g.pre ++ (ifs.map R.g.binder ++ [maj]))
      (Expr.mkAppN (R.g.motVar (R.rd.recCls.getD c 0))
        (ifs ++ [.fvar (R.g.pre.length + ifs.length) maj])) := by
    rw [← List.append_assoc]; exact hok
  have hzfit' : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) zs := by
    have h := hzfit
    simp only [teleS] at h
    rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hψ, hTeq, hrP, List.append_assoc,
      evalTele_closeTelescope_prefix ρ₀ hok'] at h
    rw [openTele_congr_M_rnf hag ρ₀ _ σ₀ 0 hpreR]
    exact h
  -- the class check's certificate, then the recursors' model
  have hwd := hpin ψ zs hzfit' c hc hmo d hd
  have hRd : RNF envC d := by
    have hR : RNF envC t.1.type := RNF.of_constsResolve hres
    rw [hTeq] at hR
    have hmR := (RNF.closeTelescope _ _ _ hR).1 maj (by simp)
    rw [hmajE] at hmR
    exact ((RNF.mkAppN _ _).mp hmR).2 d (List.mem_append_left _ hd)
  exact (WD_congr_M_rnf hag ρ₀ hRd).mp hwd

end Run

end ConLeche.Model
