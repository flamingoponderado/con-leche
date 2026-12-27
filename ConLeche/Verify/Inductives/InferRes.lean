module

public import ConLeche.Kernel.Checker
public import ConLeche.Rules.Rel
public import ConLeche.Verify.EnvExt
public import ConLeche.Verify.Leaves
import ConLeche.Verify.Rules.Bridge

public section

/-!
# Resolution read off an inference, and a spine check at an extension

* `infer_res` — a term inferred at the full grade resolves in the environment when the types
  its leaves carry do (the inference looked every constant up);
* `checkSpineAt_ext` — the pure checker's spine check gives the same answer at an extension of
  the environment, on subjects that resolve before it (`knot_ext`).
-/

namespace ConLeche
open Verify (Res EnvExt res_forall res_instantiate1)

/-- An instantiation's constants include the body's. -/
theorem res_of_instantiate1 {env : Env} (v : Expr) :
    ∀ (e : Expr) (k : Nat), Res env (e.instantiate1 v k) → Res env e := by
  intro e
  induction e with
  | bvar i => intro _ _; rfl
  | app f a ihf iha =>
    intro k h
    simp only [Res, Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at ihf iha h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b iht ihb =>
    intro k h
    simp only [Res, Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b iht ihb =>
    intro k h
    simp only [Res, Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v' b iht ihv ihb =>
    intro k h
    simp only [Res, Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at iht ihv ihb h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s j e ih =>
    intro k h
    simp only [Res, Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at ih h ⊢
    exact ⟨h.1, ih k h.2⟩
  | _ => intro k h; exact h

private theorem leaves_open {env : Env} {b ty : Expr} {d : Nat}
    (hb : ∀ l ∈ b.fvarLeaves, Res env l.2) (ht : ∀ l ∈ ty.fvarLeaves, Res env l.2)
    (h : Res env ty) : ∀ l ∈ (b.instantiate1 (.fvar d ty)).fvarLeaves, Res env l.2 := by
  intro l hl
  rcases Expr.fvarLeaves_instantiate1 b 0 hl with hl | hl
  · exact hb l hl
  · simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact h
    · exact ht l hl

/-- **An inferred term resolves** where its leaves' types do (at the full grade). -/
theorem infer_res {env : Env} :
    ∀ {g : Rules.Grade} {d : Nat} {e t : Expr}, Rules.Infer env g d e t → g = .full →
      (∀ l ∈ e.fvarLeaves, Res env l.2) → Res env e
  | _, _, _, _, .sort, _, _ => rfl
  | _, _, _, _, .fvar _, _, hl => by
    simp only [Res, Expr.constsResolve]
    exact hl _ (by simp [Expr.fvarLeaves]; exact Or.inl rfl)
  | _, _, _, _, .const hf _, _, _ => by
    simp only [Res, Expr.constsResolve, hf, Option.isSome_some]
  | _, _, _, _, .natLit h, _, _ => by
    simpa [Res, Expr.constsResolve, natLitStored] using h
  | _, _, _, _, .strLit h _, _, _ => by
    simp_all [Res, Expr.constsResolve]
  | _, _, _, _, .byteLit h _, _, _ => by
    simpa [Res, Expr.constsResolve] using h
  | _, _, _, _, .forallE h1 _ h3 _, hg, hl => by
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    have h1' := infer_res h1 hg fun l h => hl l (.inl h)
    have h3' := res_of_instantiate1 _ _ 0 (infer_res h3 hg
      (leaves_open (fun l h => hl l (.inr h)) (fun l h => hl l (.inl h)) h1'))
    simp only [Res, Expr.constsResolve, Bool.and_eq_true] at h1' h3' ⊢
    exact ⟨h1', h3'⟩
  | _, _, _, _, .lam h1 _ h3, hg, hl => by
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    have h1' := infer_res (h1 hg) rfl fun l h => hl l (.inl h)
    have h3' := res_of_instantiate1 _ _ 0 (infer_res h3 hg
      (leaves_open (fun l h => hl l (.inr h)) (fun l h => hl l (.inl h)) h1'))
    simp only [Res, Expr.constsResolve, Bool.and_eq_true] at h1' h3' ⊢
    exact ⟨h1', h3'⟩
  | _, _, _, _, .letE h1 _ h3 _ h5, hg, hl => by
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    have h1' := infer_res (h1 hg) rfl fun l h => hl l (.inl (.inl h))
    have h3' := infer_res (h3 hg) rfl fun l h => hl l (.inl (.inr h))
    have h5' := res_of_instantiate1 _ _ 0 (infer_res h5 hg fun l h => by
      rcases Expr.fvarLeaves_instantiate1 _ 0 h with h | h
      · exact hl l (.inr h)
      · exact hl l (.inl (.inr h)))
    simp only [Res, Expr.constsResolve, Bool.and_eq_true] at h1' h3' h5' ⊢
    exact ⟨⟨h1', h3'⟩, h5'⟩
  | _, _, _, _, .app h1 _ h3 _, hg, hl => by
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    have h1' := infer_res h1 hg fun l h => hl l (.inl h)
    have h3' := infer_res (h3 hg) rfl fun l h => hl l (.inr h)
    simp only [Res, Expr.constsResolve, Bool.and_eq_true] at h1' h3' ⊢
    exact ⟨h1', h3'⟩
  | _, _, _, _, .proj (sn := sn) h1 _ _ hp _ _ _, hg, hl => by
    simp only [Expr.fvarLeaves] at hl
    have h1' := infer_res h1 hg hl
    have hs : (env.find? sn).isSome = true := by
      unfold Env.findProj? Env.findTable? at hp
      split at hp
      · rename_i tbl htb
        split at htb
        · assumption
        · exact nomatch htb
      · exact nomatch hp
    simp only [Res, Expr.constsResolve, Bool.and_eq_true] at h1' ⊢
    exact ⟨hs, h1'⟩

/-- **A spine check moves to an extension** on subjects resolving before it (the knot at an
extension, `knot_ext`). -/
theorem checkSpineAt_ext {env₁ env₂ : Env} (hx : EnvExt env₁ env₂) (d : Nat) :
    ∀ (ds : List Expr) {T : Expr}, Res env₁ T → (∀ a ∈ ds, Res env₁ a) →
      checkSpineAt (pureOps .verified) env₂ d T ds
        = checkSpineAt (pureOps .verified) env₁ d T ds
  | [], _, _, _ => rfl
  | a :: as, T, hT, hds => by
    have ha := hds a List.mem_cons_self
    unfold checkSpineAt
    cases T with
    | forallE ty body =>
      obtain ⟨hty, hb⟩ := res_forall.mp hT
      obtain ⟨hinf, hP⟩ := (Verify.knot_ext .verified hx false).infer d ha
      have ht : (pureOps .verified).hasType env₂ d a ty = (pureOps .verified).hasType env₁ d a ty := by
        show (inferTypeCore .verified false env₂ d a >>= fun ta =>
            isDefEqCore .verified false env₂ d ta ty) =
          (inferTypeCore .verified false env₁ d a >>= fun ta =>
            isDefEqCore .verified false env₁ d ta ty)
        rw [show inferTypeCore .verified false env₂ d a = inferTypeCore .verified false env₁ d a
          from hinf]
        cases hi : inferTypeCore .verified false env₁ d a with
        | error e => rfl
        | ok ta =>
          obtain ⟨hdq, -⟩ := (Verify.knot_ext .verified hx false).defeq d (hP ta hi) hty
          exact hdq
      simp only
      rw [ht]
      cases (pureOps .verified).hasType env₁ d a ty with
      | error e => rfl
      | ok b =>
        cases b with
        | true =>
          simp only [bind, Except.bind, ↓reduceIte]
          exact checkSpineAt_ext hx d as (res_instantiate1 ha body 0 hb)
            fun x hx' => hds x (List.mem_cons_of_mem _ hx')
        | false => rfl
    | _ => rfl

end ConLeche
