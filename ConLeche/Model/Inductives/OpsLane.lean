module

public import ConLeche.Verify.Inductives.OpsW
public import ConLeche.Model.OpsSound
public import ConLeche.Verify.Inductives.TyLane
public import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.CertsSound
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Shift

public section

/-!
# The generated-recursor lane over an operations record: the kit (fork `ops-sound`, second pilot)

The lane (`GenRecStage`, `GenFrame`, `GenDeclRun`, `GenExtraRun`, `GenOutFit1`) infers the
generated recursor type once, whole, and then manufactures runs on its pieces by inverting that
run.  An operations record other than the kernel's own has no run on a piece.  What replaces
each kind of site:

* **A piece behind binders the consumer's own fit covers** (the prefix, the fields): the
  stored type's grading peels to it (`wdOpen_of_WDTy_closeTelescope`, `wdOpen_dom_at`).
* **A piece behind a binder whose domain may be empty at the consumer's valuation** (an `ih`
  binder behind the earlier `ih` binders; the minor premise's conclusion; the major behind the
  index binders): peeling stops there (`WD_forallE_of_not_mem`: a `∀` over an empty type is
  graded whatever its body).  The piece needs a row of its own: `TyLane`'s `dom` and `minor`,
  read by `domOk_row`.
* **The fit of a spine's arguments to the head's telescope**: the grading of the spine does not
  give it where the head is a proof (`WD_mkAppN_of_head_pt`).  It comes from the per-argument
  answers of `checkSpineAt` or of `TyLane.spine`: `checkSpineAt_sem`, `spineRow_sem`,
  `fitsS_of_certs`.
* **A run moved to another depth** (`inferTypeCore_depth_inv`): a row holds at every larger
  depth (`inferRow_depth`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level CheckerOps CheckM BVarIdx push ρ₀ σ₀)
open ConLeche.Model.Rules (InferSemFull RedSem DefEqSem CertsFSem)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Where peeling stops -/

section Obstructions

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-- **A `∀` over an empty type is graded whatever its body.**  So the grading of a telescope
says nothing of what lies behind a binder whose domain has no member at the valuation. -/
theorem WD_forallE_of_not_mem {ρ : BVarIdx → V} {A B : Expr} (hA : WellDenotedTy M φ σ ρ A)
    (hE : ∀ x, ¬ x ∈ˢ eval M φ σ ρ A) : WellDenoted M φ σ ρ (.forallE A B) := by
  rw [WD_forallE]
  exact ⟨hA.1, hA.2, fun x hx => absurd hx (hE x), fun x hx => absurd hx (hE x)⟩

/-- **A spine whose head is the point is graded whatever its (graded) arguments.**  So the
grading of an application of a proof (a constructor of a `Prop`-valued family, a
small-eliminating recursor) says nothing of the fit of its arguments. -/
theorem WD_mkAppN_of_head_pt {ρ : BVarIdx → V} : ∀ (as : List Expr) {f : Expr},
    WellDenoted M φ σ ρ f → eval M φ σ ρ f = pt → (∀ a ∈ as, WellDenoted M φ σ ρ a) →
    WellDenoted M φ σ ρ (Expr.mkAppN f as)
  | [], _, hf, _, _ => hf
  | a :: as, f, hf, hpt, has =>
    WD_mkAppN_of_head_pt as (f := .app f a)
      (by rw [WD_app, hpt]; exact ⟨hf, has a List.mem_cons_self, appliesTo_pt _⟩)
      (by rw [eval_app, hpt, app_pt])
      (fun x hx => has x (List.mem_cons_of_mem a hx))

end Obstructions

set_option linter.unusedSectionVars false
variable {ops : CheckerOps CheckM} [hWO : ConLeche.OpsW ops] {env₀ env : Env} {M₀ : Name → List Nat → V}

/-! ## Rows from queries -/

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The sort row of a queried domain**: framed, inferred, its type ensured a sort, it is a
graded type at every valuation placing its leaves. -/
theorem domOk_row (hcl : OpsClaims ops env M φ) {d : Nat} {e : Expr}
    (h : ConLeche.DomOk ops env d e) (hf : Frame d e) {σ : Nat → V} (hσ : FvarsOk M φ σ e) :
    WellDenotedTy M φ σ ρ₀ e := by
  obtain ⟨t, u, hinf, hens⟩ := h
  obtain ⟨hwd, hm⟩ := sortRowAtF hcl hinf hens hf σ hσ
  exact ⟨hwd, IsTy_of_mem_univ hm⟩

/-- **A row holds at every larger depth** (in place of `inferTypeCore_depth_inv`): the depth
of a row only bounds the subject's free variables. -/
theorem inferRow_depth {d d' : Nat} {e t : Expr}
    (hrow : InferSemFull M φ d e t) (hle : d ≤ d') (hf : Frame d e) :
    InferSemFull M φ d' e t := fun _ => by
  obtain ⟨hft, hsub, hsem⟩ := hrow hf
  exact ⟨⟨ConLeche.Expr.WScoped.mono hle hft.1, hft.2⟩, hsub, hsem⟩

/-! ## The spine kit: the arguments of a checked spine fit the telescope -/

/-- **`checkSpineAt` over any operations record, on values**: each argument's inferred type is
compared with its binder's domain, so the two rows per argument are the certificate motive
`CertsFSem` (`CertsF.cert_sound`). -/
theorem checkSpineAt_sem (hcl : OpsClaims ops env M φ) {d : Nat} :
    ∀ {ds : List Expr} {T : Expr}, ConLeche.checkSpineAt ops env d T ds = .ok () →
      CertsFSem M φ d T ds :=
  checkSpineAt_rows hcl.infer hcl.defeq

/-- `SpineRow`, on values: as `checkSpineAt_sem`, a derivable comparison read by the rules'
soundness. -/
theorem spineRow_sem (m : EnvModel V env) (hO : OpsAt ops env m.M) {d : Nat} :
    ∀ {ds : List Expr} {T : Expr}, ConLeche.SpineRow ops env d T ds → CertsFSem m.M φ d T ds
  | [], _, _ => Rules.CertsF.nil_sound
  | a :: as, T, h => by
    match T, h with
    | .forallE ty body, ⟨⟨ta, hta, hb⟩, h⟩ =>
      refine Rules.CertsF.cert_sound ((hO.cl φ).infer hta) ?_ (spineRow_sem m hO h)
      rcases hb with hb | hb
      · exact (hO.cl φ).defeq hb
      · exact Rules.defeq_sound m (rulesInputsS_of m hO.off φ) hb

/-- **The arguments of a checked spine are graded and fit the telescope.**  The head's type `T`
is given (the constructor's or the family's stored type at the levels) and the spine was checked
against it argument by argument. -/
theorem fitsS_of_certs {d : Nat} {ds : List Expr} {T : Expr} (h : CertsFSem M φ d T ds)
    (hfT : Frame d T) (hds : ∀ x ∈ ds, Frame d x)
    (hsp : (T.stripPis ds.length).isSome = true) (σ : Nat → V) (hσT : FvarsOk M φ σ T)
    (hσ : ∀ x ∈ ds, FvarsOk M φ σ x) (hwT : WellDenoted M φ σ ρ₀ T) :
    (∀ x ∈ ds, WellDenoted M φ σ ρ₀ x) ∧
      FitsS (evalTele M φ σ ds.length ρ₀ T) (ds.map (eval M φ σ ρ₀)) := by
  obtain ⟨hwd, hpeel⟩ := h hfT hds σ hσT hσ hwT
  exact ⟨hwd, Rules.fitsS_of_peelFit ds (fun a ha => (hds a ha).2.1) hsp hpeel⟩

end ConLeche.Model
