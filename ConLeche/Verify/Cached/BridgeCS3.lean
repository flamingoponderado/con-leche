module

import ConLeche.Verify.IndFrame
public import ConLeche.Verify.Cached.BridgeCS1
import ConLeche.Verify.Cached.NestPosC

public section

/-!
# Cached shared-state walks, part 3: the per-member install stages

The single-environment stages of the inductive install
(`checkStructDomsAt`, the telescope loop, `checkSumCtors`) and the
recursor conformance check's generator (`checkNativeRec`), as triples
between the `sharedOpsC` and `(pureOps mode)` instantiations.  The per-site scoping facts mirror
`ConLeche/Verify/BridgeWfImp.lean`'s `_wfimp` walks one for one; the
`FEnv`-to-`Env` step is `ConLeche/Verify/CheckerF.lean`'s `_eq`/`_push`
family and happens in `ConLeche/Verify/Cached/BridgeCS4.lean`, so
everything here is stated over the generic functions.

The walks are `Std.WP` triples proved by `vcgen` and `grind`
(`ConLeche/Verify/Cached/Grind.lean`, `SimCS.lean`'s shared operations'
triples).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche
open ConLeche.Expr
open Expr
open Std.WP
open scoped Lean.Order

variable {mode : CheckMode}

/-! ## Opened telescopes are scoped

Keyed by the opening's own equation, so that `grind` reads the scope of
a variable or of the body off the telescope it came from. -/

/-- An opened telescope's variables carry types scoped at their own
frame. -/
theorem openers_fvarTypeD_WScoped {n off : Nat} {e : Expr} {fvs : List Expr} {body : Expr}
    (h : openPisAtFvars n e off = some (fvs, body)) (he : WScoped off e) {i : Nat} {x : Expr}
    (hx : fvs[i]? = some x) : WScoped (off + i) x.fvarTypeD := by
  obtain ⟨ty, rfl⟩ := openPisAtFvars_index n e off h i x hx
  have hw := (openPisAtFvars_WScoped n e off h he).1 _ (List.mem_of_getElem? hx)
  simp only [WScoped] at hw
  exact hw.2
grind_pattern [conleche_grind] openers_fvarTypeD_WScoped =>
  openPisAtFvars n e off, some (fvs, body), fvs[i]?, x.fvarTypeD where
  guard openPisAtFvars n e off = some (fvs, body)
  guard fvs[i]? = some x

/-- The same, read through the domains' list. -/
theorem openers_doms_WScoped {n off : Nat} {e : Expr} {fvs : List Expr} {body : Expr}
    (h : openPisAtFvars n e off = some (fvs, body)) (he : WScoped off e) {i : Nat} {x : Expr}
    (hx : (fvs.map Expr.fvarTypeD)[i]? = some x) {d : Nat} (hd : d = off + i) :
    WScoped d x := by
  subst hd
  rw [List.getElem?_map] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact openers_fvarTypeD_WScoped h he hy
grind_pattern [conleche_grind] openers_doms_WScoped =>
  openPisAtFvars n e off, some (fvs, body), (fvs.map Expr.fvarTypeD)[i]?, WScoped d x where
  guard openPisAtFvars n e off = some (fvs, body)
  guard (fvs.map Expr.fvarTypeD)[i]? = some x

/-- An opened telescope's body is scoped past the telescope. -/
theorem openers_body_WScoped {n off : Nat} {e : Expr} {fvs : List Expr} {body : Expr}
    (h : openPisAtFvars n e off = some (fvs, body)) (he : WScoped off e) :
    WScoped (off + n) body :=
  (openPisAtFvars_WScoped n e off h he).2
grind_pattern [conleche_grind] openers_body_WScoped =>
  openPisAtFvars n e off, some (fvs, body) where
  guard openPisAtFvars n e off = some (fvs, body)

/-- A telescope instantiated at variables scoped one after the other has its domains scoped at
their own frames, and its residual past them. -/
theorem instPisAt_scoped : ∀ (args : List Expr) {off : Nat} {e r : Expr} {ds : List Expr},
    (∀ (i : Nat) (a : Expr), args[i]? = some a → WScoped (off + i + 1) a) → WScoped off e →
    Expr.instPisAt args e = some (ds, r) →
    (∀ (i : Nat) (x : Expr), ds[i]? = some x → WScoped (off + i) x) ∧
      WScoped (off + args.length) r
  | [], off, e, r, ds, _, he, h => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun i x hx => nomatch hx), he⟩
  | a :: as, off, .forallE dom body, r, ds, ha, he, h => by
    simp only [Expr.instPisAt, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨ds', rest', hrec, hds⟩ := h
    simp only [Prod.mk.injEq] at hds
    obtain ⟨rfl, rfl⟩ := hds
    simp only [WScoped] at he
    have h0 : WScoped (off + 1) a := ha 0 a rfl
    obtain ⟨h1, h2⟩ := instPisAt_scoped as (off := off + 1)
      (fun i x hx => by
        have := ha (i + 1) x (by simpa using hx)
        rwa [show off + (i + 1) + 1 = off + 1 + i + 1 by omega] at this)
      (WScoped.instantiate1_gen h0 0 (he.2.mono (Nat.le_succ off))) hrec
    refine ⟨fun i x hx => ?_, by
      rw [List.length_cons, show off + (as.length + 1) = off + 1 + as.length by omega]; exact h2⟩
    cases i with
    | zero =>
      obtain rfl : dom = x := by simpa using hx
      exact he.1
    | succ i =>
      rw [show off + (i + 1) = off + 1 + i by omega]
      exact h1 i x (by simpa using hx)
  | _ :: _, _, .bvar _, _, _, _, _, h | _ :: _, _, .fvar _ _, _, _, _, _, h
  | _ :: _, _, .sort _, _, _, _, _, h | _ :: _, _, .const _ _, _, _, _, _, h
  | _ :: _, _, .app _ _, _, _, _, _, h | _ :: _, _, .lam _ _, _, _, _, _, h
  | _ :: _, _, .letE _ _ _, _, _, _, _, h | _ :: _, _, .lit _, _, _, _, _, h
  | _ :: _, _, .proj _ _ _, _, _, _, _, h => by simp [Expr.instPisAt] at h

/-- A second telescope at an opened telescope's variables: scoped. -/
theorem openers_inst_scoped {n off : Nat} {e c : Expr} {fvs ds : List Expr} {body r : Expr}
    (h : openPisAtFvars n e off = some (fvs, body)) (he : WScoped off e)
    (hc : WScoped off c) (hi : Expr.instPisAt fvs c = some (ds, r)) :
    (∀ (i : Nat) (x : Expr), ds[i]? = some x → WScoped (off + i) x) ∧ WScoped (off + n) r := by
  have hl : fvs.length = n := ConLeche.Verify.openPisAtFvars_length n h
  rw [← hl]
  refine instPisAt_scoped fvs (fun i a ha => ?_) hc hi
  obtain ⟨ty, rfl⟩ := openPisAtFvars_index n e off h i a ha
  have := openers_fvarTypeD_WScoped h he ha
  simp only [WScoped]
  exact ⟨by omega, this⟩

/-- Its domains, at their frames. -/
theorem openers_inst_doms_WScoped {n off : Nat} {e c : Expr} {fvs ds : List Expr} {body r : Expr}
    (h : openPisAtFvars n e off = some (fvs, body)) (he : WScoped off e)
    (hc : WScoped off c) (hi : Expr.instPisAt fvs c = some (ds, r)) {i : Nat} {x : Expr}
    (hx : ds[i]? = some x) : WScoped (off + i) x :=
  (openers_inst_scoped h he hc hi).1 i x hx
grind_pattern [conleche_grind] openers_inst_doms_WScoped =>
  openPisAtFvars n e off, some (fvs, body), Expr.instPisAt fvs c, some (ds, r), ds[i]?, some x where
  guard openPisAtFvars n e off = some (fvs, body)
  guard Expr.instPisAt fvs c = some (ds, r)
  guard ds[i]? = some x

/-- Its residual, past the telescope. -/
theorem openers_inst_body_WScoped {n off : Nat} {e c : Expr} {fvs ds : List Expr} {body r : Expr}
    (h : openPisAtFvars n e off = some (fvs, body)) (he : WScoped off e)
    (hc : WScoped off c) (hi : Expr.instPisAt fvs c = some (ds, r)) : WScoped (off + n) r :=
  (openers_inst_scoped h he hc hi).2
grind_pattern [conleche_grind] openers_inst_body_WScoped =>
  openPisAtFvars n e off, some (fvs, body), Expr.instPisAt fvs c, some (ds, r) where
  guard openPisAtFvars n e off = some (fvs, body)
  guard Expr.instPisAt fvs c = some (ds, r)

section Walks3

variable {env : Env} {s₀ : CState}

/-- The per-frame binder-domain pins at the shared operations. -/
theorem checkStructDomsAtS_spec (henv : EnvWF env) {off : Nat}
    {ds doms : List Expr}
    (hc : ∀ (i : Nat) (x : Expr), ds[i]? = some x → WScoped (off + i) x)
    (ht : ∀ (i : Nat) (x : Expr), doms[i]? = some x → WScoped (off + i) x) :
    ∀ {j : Nat} {s₀ : CState}, CSOK .verified false env s₀ →
      ⦃fun s => s = s₀⦄ checkStructDomsAt (sharedOpsC .verified (mkFEnv env)) env off ds doms j
      ⦃fun v s' => CSOK .verified false env s' ∧
        (checkStructDomsAt (pureOps .verified) env off ds doms j) = .ok v; ⊤⦄ := by
  intro j
  induction j with
  | zero =>
    intro _ _
    sym only [conleche_grind, checkStructDomsAt.eq_1] => vcgen [checkStructDomsAt] <;> finish
  | succ j ih =>
    intro _ _
    sym only [conleche_grind, checkStructDomsAt.eq_2, unwrapOr] =>
      vcgen [checkStructDomsAt, unwrapOr, defeqS_spec henv, ih] <;> finish

/-- The former's telescope stage: the former, scoped. -/
theorem checkSumTeleS_spec {n : Nat} {cvTa₀ : ConstantVal}
    (hs : CSOK .verified false env s₀) (hTw : WScoped 0 cvTa₀.type) :
    ⦃fun s => s = s₀⦄ (checkSumTele n cvTa₀ : CheckCM _)
    ⦃fun v s' => CSOK .verified false env s' ∧ (checkSumTele n cvTa₀ : CheckM _) = .ok v ∧
      WScoped 0 v.1.type; ⊤⦄ := by
  sym only [conleche_grind, checkSumTele.eq_1] =>
    vcgen [checkSumTele] <;> finish

/-- Stage 2 (one constructor, the constructor and its field count
explicit) at the shared operations. -/
theorem checkSumCtorS_spec (henv : EnvWF env) {env₀ : Env}
    {T : Name} {lps : List Name} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC : ConstantVal} {nF : Nat} {cvTa : ConstantVal}
    (hTf : cvTa.type.hasFvar = false) (hs : CSOK .verified false env s₀) :
    ⦃fun s => s = s₀⦄ checkSumCtor (sharedOpsC .verified (mkFEnv env)) env₀ env T lps nP
        nIdx resSort isProp large cvC nF cvTa
    ⦃fun v s' => CSOK .verified false env s' ∧ checkSumCtor (pureOps .verified) env₀ env T lps nP
        nIdx resSort isProp large cvC nF cvTa = .ok v; ⊤⦄ := by
  -- `gen := 13` (the default 8 fails): the pure side is a chain of ten binds, each one
  -- E-matching generation deeper than the last
  sym only [conleche_grind, checkSumCtor.eq_1, unwrapOr, FvsWS,
      wscoped_of_hasFvar_false (d := 0) hTf] =>
    vcgen [checkSumCtor, unwrapOr, checkConstantValS_spec henv hs,
      checkStructDomsAtS_spec henv, checkStructFieldSortsIS_spec henv] <;>
      finish (gen := 13)

/-- Stage 2, the whole constructor list: every constructor is checked
at the *same* environment (the one holding the type former alone), so
the walk is a plain induction on the list. -/
theorem checkSumCtorsS_spec (henv : EnvWF env) {env₀ : Env}
    {T : Name} {lps : List Name} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal} (hTf : cvTa.type.hasFvar = false) :
    ∀ {cs : List (ConstantVal × Nat)} {s₀ : CState}, CSOK .verified false env s₀ →
      ⦃fun s => s = s₀⦄ checkSumCtors (sharedOpsC .verified (mkFEnv env)) env₀ env T lps
          nP nIdx resSort isProp large cvTa cs
      ⦃fun v s' => CSOK .verified false env s' ∧ checkSumCtors (pureOps .verified) env₀ env T lps
          nP nIdx resSort isProp large cvTa cs = .ok v; ⊤⦄ := by
  intro cs
  induction cs with
  | nil =>
    intro _ _
    sym only [conleche_grind, checkSumCtors.eq_1] => vcgen [checkSumCtors] <;> finish
  | cons _ cs ih =>
    intro _ _
    sym only [conleche_grind, checkSumCtors.eq_2] =>
      vcgen [checkSumCtors, checkSumCtorS_spec henv hTf, ih] <;> finish

/-! ### The recursor conformance check's generator (#188) -/

end Walks3

end ConLeche.Cached
