module

public import ConLeche.Model.Rules.OpenKit
public import ConLeche.Model.Harvest
import ConLeche.Verify.IndFrame
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
public import ConLeche.Semantics.EvalGen

public section

/-!
# A telescope read at another telescope's variables

The block checks open ONE telescope (member 0's parameters, a type former's, a stored recursor's)
at the free variables `0, 1, …` and read every telescope compared with it AT those variables
(`Expr.instPisAt`; official's `m_params`).  A free variable carries the type it was opened with, so
the second telescope's domains mention the first one's annotations.  At a fit of BOTH telescopes
that is harmless: the variables are placed by the first telescope's opening, and the second's
domains and residual read as its own binders' (`instTele_at`, `instDom_fit`).

* `open_at_fit`, `openDom_fit`: a closed telescope opened at its own variables, at a fit;
* `instPisAt_reads`: the residual of an instantiation at free variables, as the telescope's body;
* `instTele_at`, `instDom_fit`: the second telescope, at a common fit.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level BVarIdx openPisAtFvars σ₀ ρ₀ push)
open ConLeche.Model.Rules (setFList stripPis_mono)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## A closed telescope at its own variables -/

/-- Setting levels to the values they already hold changes nothing. -/
theorem setFList_self : ∀ (zs : List V) (σ : Nat → V) (i : Nat),
    (∀ k, k < zs.length → σ (i + k) = zs.getD k empty) → Rules.setFList σ i zs = σ
  | [], _, _, _ => Rules.setFList_nil _ _
  | z :: zs, σ, i, h => by
    have h0 : setF σ i z = σ := by
      funext l; unfold setF
      split
      · next hl => subst hl; simpa using (h 0 (by simp)).symm
      · rfl
    rw [Rules.setFList_cons, h0]
    exact setFList_self zs σ (i + 1) fun k hk => by
      have := h (k + 1) (by simp; omega)
      rw [show i + (k + 1) = i + 1 + k by omega] at this
      simpa using this

omit [SetTheory V] in
/-- The openers are the variables `i, i + 1, …`, one per binder. -/
theorem openPisAtFvars_vars : ∀ (n : Nat) {e : Expr} {i : Nat} {fvs : List Expr} {r : Expr},
    openPisAtFvars n e i = some (fvs, r) →
      fvs.length = n ∧ ∀ j x, fvs[j]? = some x → ∃ ty, x = Expr.fvar (i + j) ty
  | 0, e, i, fvs, r, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun j x hx => nomatch hx⟩
  | n + 1, .forallE A B, i, fvs, r, h => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨hl, hv⟩ := openPisAtFvars_vars n hop
      refine ⟨by simp [hl], fun j x hx => ?_⟩
      cases j with
      | zero => exact ⟨A, by simpa using hx.symm⟩
      | succ j =>
        obtain ⟨ty, hty⟩ := hv j x (by simpa using hx)
        exact ⟨ty, by rw [hty]; congr 1; omega⟩
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h

omit [SetTheory V] in
/-- Instantiating at a variable adds no binder. -/
theorem stripPis_instantiate1_rev : ∀ (n : Nat) {B : Expr} {d k : Nat} {A : Expr},
    ((B.instantiate1 (.fvar d A) k).stripPis n).isSome = true → (B.stripPis n).isSome = true
  | 0, _, _, _, _, _ => by simp [Expr.stripPis]
  | n + 1, B, d, k, A, h => by
    cases B with
    | forallE T C =>
      simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at h ⊢
      exact stripPis_instantiate1_rev n h
    | bvar j =>
      simp only [Expr.instantiate1] at h
      split at h
      · simp [Expr.stripPis] at h
      · split at h <;> simp [Expr.stripPis] at h
    | _ => simp [Expr.instantiate1, Expr.stripPis] at h

omit [SetTheory V] in
theorem stripPis_of_openPisAtFvars : ∀ (n : Nat) {e : Expr} {d : Nat} {xs : List Expr}
    {r : Expr}, openPisAtFvars n e d = some (xs, r) → (e.stripPis n).isSome = true
  | 0, _, _, _, _, _ => by simp [Expr.stripPis]
  | n + 1, .forallE A B, d, xs, r, h => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop =>
      simp only [Expr.stripPis, Option.isSome_map]
      exact stripPis_instantiate1_rev n (stripPis_of_openPisAtFvars n hop)
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h

omit [SetTheory V] in
theorem fvarsBelow_zero_of_hasFvar {e : Expr} (h : e.hasFvar = false) : Expr.fvarsBelow 0 e := by
  induction e <;> simp_all [Expr.hasFvar, Expr.fvarsBelow]

/-- A free-variable-free telescope's body reads no free variable. -/
theorem eval_piBody_fvar_irrel {e : Expr} (h : e.hasFvar = false) (σ σ' : Nat → V) (n : Nat)
    (ρ : Nat → V) : eval M φ σ ρ (piBody n e) = eval M φ σ' ρ (piBody n e) :=
  eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) ρ
    (Rules.fvarsBelow_piBody n (fvarsBelow_zero_of_hasFvar h))

theorem WD_piBody_fvar_irrel {e : Expr} (h : e.hasFvar = false) (σ σ' : Nat → V) (n : Nat)
    (ρ : Nat → V) :
    WellDenoted M φ σ ρ (piBody n e) ↔ WellDenoted M φ σ' ρ (piBody n e) :=
  WD_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) ρ
    (Rules.fvarsBelow_piBody n (fvarsBelow_zero_of_hasFvar h))

/-- **A closed telescope opened at `0`, at a valuation holding a fit at its levels**: the
openers are placed, and the residual reads as the body under the values. -/
theorem open_at_fit {T : Expr} {n : Nat} {fvs : List Expr} {r : Expr}
    (hop : openPisAtFvars n T 0 = some (fvs, r)) (hf : T.hasFvar = false)
    (hb : T.looseBVarsBounded 0 = true) (hs : (T.stripPis n).isSome = true)
    (hwd : WellDenoted M φ σ₀ ρ₀ T) {ps : List V}
    (hfit : FitsS (evalTele M φ σ₀ n ρ₀ T) ps) {σ : Nat → V}
    (hσ : ∀ l, l < n → σ l = ps.getD l empty) :
    (∀ x ∈ fvs, FvarsOk M φ σ x) ∧ FvarsOk M φ σ r ∧
      eval M φ σ ρ₀ r = eval M φ σ₀ (pushList ps ρ₀) (piBody n T) ∧
      (WellDenoted M φ σ ρ₀ r ↔ WellDenoted M φ σ₀ (pushList ps ρ₀) (piBody n T)) := by
  have hlen := hfit.length_eq
  have hfr := frame0_of_closed hf hb
  have hfit' : FitsS (evalTele M φ σ n ρ₀ T) ps := by
    rw [evalTele_fvar_irrel σ σ₀ _ _ hf]; exact hfit
  obtain ⟨-, hσr, hσx, hev, hwdr, -⟩ := Rules.openPisAtFvars_sem n ps σ hop hfr hs hlen
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hf))
    ((WD_fvar_irrel hf σ₀ σ ρ₀).mp hwd) hfit'
  have hself : Rules.setFList σ 0 ps = σ :=
    setFList_self ps σ 0 fun k hk => by rw [Nat.zero_add]; exact hσ k (by omega)
  rw [hself] at hσr hσx hev hwdr
  refine ⟨hσx, hσr, by rw [hev, eval_piBody_fvar_irrel hf σ σ₀], ?_⟩
  rw [hwdr, WD_piBody_fvar_irrel hf σ σ₀]

/-- **An opened domain at a fit** reads as the telescope's domain there (the domain of the
`k`-th binder, opened at the fit's values). -/
theorem openDom_fit {n : Nat} {X : Expr} {fvsX : List Expr} {rX : Expr}
    (hf : X.hasFvar = false) (hb : X.looseBVarsBounded 0 = true) (hs : (X.stripPis n).isSome = true)
    (hw : WellDenoted M φ σ₀ ρ₀ X) (hopX : ConLeche.openPisAtFvars n X 0 = some (fvsX, rX)) :
    ∀ k, k < n → ∀ zs : List V, zs.length = k → FitsS (evalTele M φ σ₀ k ρ₀ X) zs →
      ∃ D, fvsX[k]? = some (.fvar (0 + k) D) ∧ Frame k D ∧
        FvarsOk M φ (setFList σ₀ 0 zs) D ∧
        WellDenotedTy M φ (setFList σ₀ 0 zs) ρ₀ D ∧
        eval M φ (setFList σ₀ 0 zs) ρ₀ D = eval M φ σ₀ (pushList zs ρ₀) (piDom k X) := by
  intro k hk zs hl hfit
  obtain ⟨fvsk, D, B, hopk, hfvk⟩ := Rules.openPisAtFvars_dom n hopX k hk
  have hs1 : (X.stripPis (k + 1)).isSome = true := Rules.stripPis_mono hs (by omega)
  obtain ⟨hfr, hσr, -, -, -, hdomk⟩ := Rules.openPisAtFvars_sem k zs σ₀ hopk
    (frame0_of_closed hf hb) (Rules.stripPis_mono hs (by omega)) hl
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hf)) hw hfit
  obtain ⟨hev, hwd⟩ := hdomk hs1 D B rfl
  rw [Nat.zero_add] at hfr
  obtain ⟨hfD, -, -, -, hsD, -⟩ := Rules.Frame.binder (Or.inr rfl) hfr
  have hT := Rules.WD_piDom_of_fit k hs1 hw hfit
  refine ⟨D, hfvk, hfD, hσr.of_subset hsD, ⟨(hwd ρ₀).mpr hT.1, ?_⟩, hev ρ₀⟩
  rw [hev ρ₀]; exact hT.2

/-! ## A telescope at given variables -/

omit [SetTheory V] in
/-- The domains of an instantiation, positionally: the `k`-th is the domain of what the first `k`
arguments leave. -/
theorem instPisAt_dom : ∀ (args : List Expr) {ty r : Expr} {ds : List Expr},
    Expr.instPisAt args ty = some (ds, r) →
    ds.length = args.length ∧ ∀ k, k < args.length → ∃ D B,
      Expr.instPisAt (args.take k) ty = some (ds.take k, .forallE D B) ∧ ds[k]? = some D
  | [], ty, r, ds, h => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | a :: as, .forallE dom body, r, ds, h => by
    simp only [Expr.instPisAt, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨ds', rest', hrec, hds⟩ := h
    simp only [Prod.mk.injEq] at hds
    obtain ⟨rfl, rfl⟩ := hds
    obtain ⟨hl, hd⟩ := instPisAt_dom as hrec
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨dom, body, rfl, rfl⟩
    | succ k =>
      obtain ⟨D, B, h1, h2⟩ := hd k (by simpa using hk)
      exact ⟨D, B, by simp [Expr.instPisAt, h1], by simpa using h2⟩
  | _ :: _, .bvar _, _, _, h | _ :: _, .fvar _ _, _, _, h | _ :: _, .sort _, _, _, h
  | _ :: _, .const _ _, _, _, h | _ :: _, .app _ _, _, _, h | _ :: _, .lam _ _, _, _, h
  | _ :: _, .letE _ _ _, _, _, h | _ :: _, .lit _, _, _, h
  | _ :: _, .proj _ _ _, _, _, h => by simp [Expr.instPisAt] at h

omit [SetTheory V] in
/-- A telescope instantiated at a list has that many binders. -/
theorem stripPis_of_instPisAt : ∀ (args : List Expr) {ty r : Expr} {ds : List Expr},
    (∀ a ∈ args, ∃ i t, a = .fvar i t) →
    Expr.instPisAt args ty = some (ds, r) → (ty.stripPis args.length).isSome = true
  | [], _, _, _, _, _ => rfl
  | a :: as, .forallE dom body, r, ds, ha, h => by
    simp only [Expr.instPisAt, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨ds', rest', hrec, -⟩ := h
    have ih := stripPis_of_instPisAt as (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hrec
    obtain ⟨i, t, rfl⟩ := ha a List.mem_cons_self
    simp only [List.length_cons, Expr.stripPis, Option.isSome_map]
    exact stripPis_instantiate1_rev as.length ih
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by simp [Expr.instPisAt] at h

omit [SetTheory V] in
/-- An opening of fewer binders. -/
theorem openPisAtFvars_take : ∀ (n : Nat) {e : Expr} {i : Nat} {fvs : List Expr} {r : Expr},
    openPisAtFvars n e i = some (fvs, r) → ∀ k, k ≤ n →
      ∃ r', openPisAtFvars k e i = some (fvs.take k, r')
  | 0, e, i, fvs, r, h, k, hk => by
    obtain rfl : k = 0 := by omega
    exact ⟨e, by simp [openPisAtFvars]⟩
  | n + 1, .forallE A B, i, fvs, r, h, k, hk => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      cases k with
      | zero => exact ⟨_, by simp [openPisAtFvars]; rfl⟩
      | succ k =>
        obtain ⟨r'', h''⟩ := openPisAtFvars_take n hop k (by omega)
        exact ⟨r'', by simp [openPisAtFvars, h'']⟩
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, _, h, _, _ | _ + 1, .lam _ _, _, _, _, h, _, _
  | _ + 1, .letE _ _ _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by simp [openPisAtFvars] at h

/-- **An instantiation at free variables, on values**: the residual reads as the telescope's body
under the variables' values, and a residual binder's domain as the next binder's domain. -/
theorem instPisAt_reads {σ : Nat → V} : ∀ (args : List Expr) {ty r : Expr} {ds : List Expr},
    (∀ a ∈ args, ∃ i t, a = .fvar i t) → (ty.stripPis args.length).isSome = true →
    Expr.instPisAt args ty = some (ds, r) →
    (∀ ρ, eval M φ σ ρ r =
      eval M φ σ (pushList (args.map (eval M φ σ ρ₀)) ρ) (piBody args.length ty)) ∧
    (∀ ρ, WellDenoted M φ σ ρ r ↔
      WellDenoted M φ σ (pushList (args.map (eval M φ σ ρ₀)) ρ) (piBody args.length ty)) ∧
    ((ty.stripPis (args.length + 1)).isSome = true → ∀ D B, r = .forallE D B →
      (∀ ρ, eval M φ σ ρ D =
        eval M φ σ (pushList (args.map (eval M φ σ ρ₀)) ρ) (piDom args.length ty)) ∧
      (∀ ρ, WellDenoted M φ σ ρ D ↔
        WellDenoted M φ σ (pushList (args.map (eval M φ σ ρ₀)) ρ) (piDom args.length ty)))
  | [], ty, r, ds, _, _, h => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ D B hr => ?_⟩
    subst hr
    exact ⟨fun _ => rfl, fun _ => Iff.rfl⟩
  | a :: as, .forallE dom body, r, ds, ha, hs, h => by
    simp only [Expr.instPisAt, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨ds', rest', hrec, hds⟩ := h
    simp only [Prod.mk.injEq] at hds
    obtain ⟨rfl, rfl⟩ := hds
    obtain ⟨i, t, rfl⟩ := ha a List.mem_cons_self
    simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hs
    have hfvb : (Expr.fvar i t).looseBVarsBounded 0 = true := by simp [Expr.looseBVarsBounded]
    obtain ⟨h1, h2, h3⟩ := instPisAt_reads (σ := σ) as
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (Expr.stripPis_instantiate1_isSome as.length 0 hs) hrec
    have hl : (as.map (eval M φ σ ρ₀)).length = as.length := List.length_map _
    have hback : ∀ (X : Expr) (ρ : BVarIdx → V),
        eval M φ σ (pushList (as.map (eval M φ σ ρ₀)) ρ)
            (X.instantiate1 (.fvar i t) (0 + as.length)) =
          eval M φ σ (pushList ((Expr.fvar i t :: as).map (eval M φ σ ρ₀)) ρ) X := by
      intro X ρ
      rw [eval_instantiate1 hfvb, eval_fvar, ← hl, ← pushList_instE, instE_zero, List.map_cons,
        eval_fvar]
      rfl
    have hbackW : ∀ (X : Expr) (ρ : BVarIdx → V),
        (WellDenoted M φ σ (pushList (as.map (eval M φ σ ρ₀)) ρ)
            (X.instantiate1 (.fvar i t) (0 + as.length)) ↔
          WellDenoted M φ σ (pushList ((Expr.fvar i t :: as).map (eval M φ σ ρ₀)) ρ) X) := by
      intro X ρ
      rw [WD_instantiate1 hfvb _ _ _ (by simp), eval_fvar, ← hl, ← pushList_instE, instE_zero,
        List.map_cons, eval_fvar]
      rfl
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun hs2 D B hr => ?_⟩
    · rw [h1, Rules.piBody_instantiate1 _ as.length 0 hs]; exact hback _ ρ
    · rw [h2, Rules.piBody_instantiate1 _ as.length 0 hs]; exact hbackW _ ρ
    · simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hs2
      obtain ⟨g1, g2⟩ := h3 (Expr.stripPis_instantiate1_isSome (as.length + 1) 0 hs2) D B hr
      refine ⟨fun ρ => ?_, fun ρ => ?_⟩
      · rw [g1, Rules.piDom_instantiate1 _ as.length 0 hs2]; exact hback _ ρ
      · rw [g2, Rules.piDom_instantiate1 _ as.length 0 hs2]; exact hbackW _ ρ
  | _ :: _, .bvar _, _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, _, h
  | _ :: _, .sort _, _, _, _, _, h | _ :: _, .const _ _, _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, _, h | _ :: _, .lam _ _, _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, _, h | _ :: _, .lit _, _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, _, h => by simp [Expr.instPisAt] at h

/-- **A closed telescope `T` read at the variables of another closed telescope `T0`**, at a
valuation holding a fit of `T0` at its levels: the residual is framed and placed, and reads as
`T`'s body under the values. -/
theorem instTele_at {T0 T : Expr} {k : Nat} {fvs ds : List Expr} {r0 r : Expr}
    (hop : openPisAtFvars k T0 0 = some (fvs, r0)) (hf0 : T0.hasFvar = false)
    (hb0 : T0.looseBVarsBounded 0 = true) (hw0 : WellDenoted M φ σ₀ ρ₀ T0)
    (hin : Expr.instPisAt fvs T = some (ds, r)) (hf : T.hasFvar = false)
    (hb : T.looseBVarsBounded 0 = true) {zs : List V}
    (hfit : FitsS (evalTele M φ σ₀ k ρ₀ T0) zs) {σ : Nat → V}
    (hσ : ∀ l, l < k → σ l = zs.getD l empty) :
    Frame k r ∧ FvarsOk M φ σ r ∧ (∀ x ∈ fvs, FvarsOk M φ σ x) ∧
      (∀ ρ, eval M φ σ ρ r = eval M φ σ₀ (pushList zs ρ) (piBody k T)) ∧
      (∀ ρ, WellDenoted M φ σ ρ r ↔ WellDenoted M φ σ₀ (pushList zs ρ) (piBody k T)) ∧
      ((T.stripPis (k + 1)).isSome = true → ∀ D B, r = .forallE D B →
        (∀ ρ, eval M φ σ ρ D = eval M φ σ₀ (pushList zs ρ) (piDom k T)) ∧
        (∀ ρ, WellDenoted M φ σ ρ D ↔ WellDenoted M φ σ₀ (pushList zs ρ) (piDom k T))) := by
  have hs0 := stripPis_of_openPisAtFvars k hop
  obtain ⟨hσx, -, -, -⟩ := open_at_fit hop hf0 hb0 hs0 hw0 hfit hσ
  obtain ⟨hl, hv⟩ := openPisAtFvars_vars k hop
  have hvar : ∀ a ∈ fvs, ∃ i t, a = Expr.fvar i t := by
    intro a ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨t, ht⟩ := hv j a hj
    exact ⟨_, t, ht⟩
  have hs := stripPis_of_instPisAt fvs hvar hin
  have hleaf : ∀ l ∈ r.fvarLeaves, ∃ a ∈ fvs, l ∈ a.fvarLeaves := by
    intro l hl'
    rcases ConLeche.instPisAt_fvarLeaves fvs T hin l hl' with h | h
    · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hf] at h; exact nomatch h
    · exact h
  have hvals : fvs.map (eval M φ σ ρ₀) = zs := by
    refine List.ext_getElem (by rw [List.length_map, hl, hfit.length_eq]) fun j h1 h2 => ?_
    have hj : j < fvs.length := by simpa using h1
    obtain ⟨t, ht⟩ := hv j _ (List.getElem?_eq_getElem hj)
    rw [List.getElem_map, ht, eval_fvar, Nat.zero_add, hσ j (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl
  obtain ⟨h1, h2, h3⟩ := instPisAt_reads (M := M) (φ := φ) (σ := σ) fvs hvar hs hin
  rw [hvals, hl] at h1 h2 h3
  have hbel := fvarsBelow_zero_of_hasFvar hf
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hσx, fun ρ => ?_, fun ρ => ?_, fun hs' D B hr => ?_⟩
  · have hw := (ConLeche.openPisAtFvars_WScoped k T0 0 hop (Expr.WScoped.of_not_hasFvar hf0)).1
    rw [Nat.zero_add] at hw
    exact (ConLeche.instPisAt_WScoped fvs T hin (Expr.WScoped.of_not_hasFvar hf) hw).2
  · refine (ConLeche.Verify.instPisAt_bounded fvs hin hb fun a ha => ?_).2
    obtain ⟨i, t, rfl⟩ := hvar a ha
    simp [Expr.looseBVarsBounded]
  · intro l hl'
    obtain ⟨a, ha, hla⟩ := hleaf l hl'
    rcases ConLeche.Verify.openPisAtFvars_leaves k hop l (Or.inr ⟨a, ha, hla⟩) with h | h
    · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hf0] at h; exact nomatch h
    · exact (ConLeche.Verify.openPisAtFvars_bounded k hop hb0).2 _ h
  · intro l hl'
    obtain ⟨a, ha, hla⟩ := hleaf l hl'
    exact hσx a ha l hla
  · rw [h1, eval_piBody_fvar_irrel hf σ σ₀]
  · rw [h2, WD_piBody_fvar_irrel hf σ σ₀]
  · obtain ⟨g1, g2⟩ := h3 hs' D B hr
    refine ⟨fun ρ => ?_, fun ρ => ?_⟩
    · rw [g1]
      exact eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) _
        (Rules.fvarsBelow_piDom k hbel)
    · rw [g2]
      exact WD_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) _
        (Rules.fvarsBelow_piDom k hbel)

/-- The levels from `i` on hold the values. -/
theorem setFList_getD : ∀ (zs : List V) (σ : Nat → V) (i l : Nat), l < zs.length →
    setFList σ i zs (i + l) = zs.getD l empty
  | z :: zs, σ, i, 0, _ => by
    rw [Rules.setFList_cons, Nat.add_zero, Rules.setFList_lt zs _ (by omega)]
    exact setF_same _ _ _
  | z :: zs, σ, i, l + 1, h => by
    rw [Rules.setFList_cons, show i + (l + 1) = i + 1 + l by omega,
      setFList_getD zs _ (i + 1) l (by simpa using h)]
    rfl

/-- **The `k`-th domain of `T` read at the variables of `T0`**, at a common fit of the first `k`
binders. -/
theorem instDom_fit {n : Nat} {T0 T : Expr} {fvs ds : List Expr} {r0 r : Expr}
    (hop : openPisAtFvars n T0 0 = some (fvs, r0)) (hf0 : T0.hasFvar = false)
    (hb0 : T0.looseBVarsBounded 0 = true) (hw0 : WellDenoted M φ σ₀ ρ₀ T0)
    (hin : Expr.instPisAt fvs T = some (ds, r)) (hf : T.hasFvar = false)
    (hb : T.looseBVarsBounded 0 = true) (hs : (T.stripPis n).isSome = true)
    (hw : WellDenoted M φ σ₀ ρ₀ T) :
    ∀ k, k < n → ∀ zs : List V, zs.length = k → FitsS (evalTele M φ σ₀ k ρ₀ T0) zs →
      FitsS (evalTele M φ σ₀ k ρ₀ T) zs →
      ∃ D, ds[k]? = some D ∧ Frame k D ∧
        FvarsOk M φ (setFList σ₀ 0 zs) D ∧
        WellDenotedTy M φ (setFList σ₀ 0 zs) ρ₀ D ∧
        eval M φ (setFList σ₀ 0 zs) ρ₀ D = eval M φ σ₀ (pushList zs ρ₀) (piDom k T) := by
  intro k hk zs hl hfit0 hfit
  obtain ⟨hlen, -⟩ := openPisAtFvars_vars n hop
  obtain ⟨r1, hopk⟩ := openPisAtFvars_take n hop k (by omega)
  obtain ⟨-, hdom⟩ := instPisAt_dom fvs hin
  obtain ⟨D, B, hink, hDk⟩ := hdom k (by omega)
  have hs1 : (T.stripPis (k + 1)).isSome = true := stripPis_mono hs (by omega)
  obtain ⟨hfr, hσr, -, -, -, hd⟩ := instTele_at hopk hf0 hb0 hw0 hink hf hb hfit0
    (σ := setFList σ₀ 0 zs) (fun l h => by
      have := setFList_getD zs σ₀ 0 l (by omega)
      rwa [Nat.zero_add] at this)
  obtain ⟨hev, hwd⟩ := hd hs1 D B rfl
  obtain ⟨hfD, -, -, -, hsD, -⟩ := Rules.Frame.binder (Or.inr rfl) hfr
  have hT := Rules.WD_piDom_of_fit k hs1 hw hfit
  refine ⟨D, hDk, hfD, hσr.of_subset hsD, ⟨(hwd ρ₀).mpr hT.1, ?_⟩, hev ρ₀⟩
  rw [hev ρ₀]; exact hT.2

/-- **The telescope past an instantiation at free variables** is the type's own past those
binders, under the variables' values. -/
theorem evalTele_instPisAt {σ : Nat → V} (m : Nat) : ∀ (args : List Expr) {ty r : Expr}
    {ds : List Expr}, (∀ a ∈ args, ∃ i t, a = .fvar i t) →
    (ty.stripPis (args.length + m)).isSome = true → Expr.instPisAt args ty = some (ds, r) →
    (r.stripPis m).isSome = true ∧
    ∀ ρ, evalTele M φ σ m ρ r =
      evalTele M φ σ m (pushList (args.map (eval M φ σ ρ₀)) ρ) (piBody args.length ty)
  | [], ty, r, ds, _, hs, h => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using hs, fun _ => rfl⟩
  | a :: as, .forallE dom body, r, ds, ha, hs, h => by
    simp only [Expr.instPisAt, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨ds', rest', hrec, hds⟩ := h
    simp only [Prod.mk.injEq] at hds
    obtain ⟨rfl, rfl⟩ := hds
    obtain ⟨i, t, rfl⟩ := ha a List.mem_cons_self
    rw [List.length_cons, show as.length + 1 + m = (as.length + m) + 1 by omega] at hs
    simp only [Expr.stripPis, Option.isSome_map] at hs
    have hfvb : (Expr.fvar i t).looseBVarsBounded 0 = true := by simp [Expr.looseBVarsBounded]
    obtain ⟨g1, g2⟩ := evalTele_instPisAt (σ := σ) m as
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (Expr.stripPis_instantiate1_isSome (as.length + m) 0 hs) hrec
    refine ⟨g1, fun ρ => ?_⟩
    have hl : (as.map (eval M φ σ ρ₀)).length = as.length := List.length_map _
    have hsb : ((piBody as.length body).stripPis m).isSome = true :=
      stripPis_piBody as.length m body hs
    rw [g2, Rules.piBody_instantiate1 _ as.length 0 (stripPis_mono hs (Nat.le_add_right _ _)),
      (evalTele_instantiate1 hfvb m _ _ _ hsb).2.1, eval_fvar, ← hl, ← pushList_instE, instE_zero,
      hl, List.map_cons, eval_fvar]
    rfl
  | _ :: _, .bvar _, _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, _, h
  | _ :: _, .sort _, _, _, _, _, h | _ :: _, .const _ _, _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, _, h | _ :: _, .lam _ _, _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, _, h | _ :: _, .lit _, _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, _, h => by simp [Expr.instPisAt] at h

/-- **A closed telescope `T` read at the variables of `T0` and opened further**: at a valuation
holding a fit of `T`'s `n + m` binders at its levels, the first `n` values a fit of `T0`, the
further openers are placed; the opened residual is placed too. -/
theorem instOpen_at_fit {T0 T : Expr} {n m : Nat} {fvs ds xs : List Expr} {r0 r r' : Expr}
    (hop : openPisAtFvars n T0 0 = some (fvs, r0)) (hf0 : T0.hasFvar = false)
    (hb0 : T0.looseBVarsBounded 0 = true) (hw0 : WellDenoted M φ σ₀ ρ₀ T0)
    (hin : Expr.instPisAt fvs T = some (ds, r)) (hf : T.hasFvar = false)
    (hb : T.looseBVarsBounded 0 = true) (hs : (T.stripPis (n + m)).isSome = true)
    (hopF : openPisAtFvars m r n = some (xs, r')) {ps zs : List V}
    (hfit0 : FitsS (evalTele M φ σ₀ n ρ₀ T0) ps)
    (hwB : WellDenoted M φ σ₀ (pushList ps ρ₀) (piBody n T))
    (hfit : FitsS (evalTele M φ σ₀ m (pushList ps ρ₀) (piBody n T)) zs) {σ : Nat → V}
    (hσ : ∀ l, l < n + m → σ l = (ps ++ zs).getD l empty) :
    Frame n r ∧ (∀ x ∈ xs, FvarsOk M φ σ x) ∧ FvarsOk M φ σ r' := by
  have hlp : ps.length = n := hfit0.length_eq
  have hlz : zs.length = m := hfit.length_eq
  obtain ⟨hl, hv⟩ := openPisAtFvars_vars n hop
  have hvar : ∀ a ∈ fvs, ∃ i t, a = Expr.fvar i t := by
    intro a ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨t, ht⟩ := hv j a hj
    exact ⟨_, t, ht⟩
  have hσp : ∀ l, l < n → σ l = ps.getD l empty := fun l h => by
    rw [hσ l (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  obtain ⟨hfr, hσr, -, -, hwd, -⟩ := instTele_at hop hf0 hb0 hw0 hin hf hb hfit0 hσp
  have hvals : fvs.map (eval M φ σ ρ₀) = ps := by
    refine List.ext_getElem (by rw [List.length_map, hl, hlp]) fun j h1 h2 => ?_
    have hj : j < fvs.length := by simpa using h1
    obtain ⟨t, ht⟩ := hv j _ (List.getElem?_eq_getElem hj)
    rw [List.getElem_map, ht, eval_fvar, Nat.zero_add, hσp j (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl
  obtain ⟨hsr, htl⟩ := evalTele_instPisAt (M := M) (φ := φ) (σ := σ) m fvs hvar
    (by rw [hl]; exact hs) hin
  have hbB : Expr.fvarsBelow 0 (piBody n T) :=
    Rules.fvarsBelow_piBody n (fvarsBelow_zero_of_hasFvar hf)
  have hfit' : FitsS (evalTele M φ σ m ρ₀ r) zs := by
    rw [htl ρ₀, hvals, hl,
      evalTele_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) m _ hbB]
    exact hfit
  obtain ⟨-, hσr', hσx, -⟩ := Rules.openPisAtFvars_sem m zs σ hopF hfr hsr hlz hσr
    ((hwd ρ₀).mpr hwB) hfit'
  have hself : setFList σ n zs = σ := setFList_self zs σ n fun k hk => by
    rw [hσ (n + k) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlp, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
  rw [hself] at hσr' hσx
  exact ⟨hfr, hσx, hσr'⟩

end ConLeche.Model
