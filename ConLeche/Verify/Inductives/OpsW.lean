module

public import ConLeche.Kernel.Checker
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.InferLeaves
public import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.EnvExt
import ConLeche.Verify.Inductives.InferRes
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.ExceptBind

public section

/-!
# Operations whose head reduction is the checker's own

The block checks are written over a record of operations (`CheckerOps`), and so is everything
proved about their runs.  What a proof reads of an INFERENCE or a CONVERSION is semantic and
comes from a contract (`Model/OpsSound.lean`); of the HEAD REDUCTION it also reads syntax — the
positivity walk's reducts keep scope, leaves, resolution, and name no member.  `OpsW ops` says
that `ops.whnf` is the pure checker's `whnf`, so those facts are the pure
checker's.  Of an inference the proofs read one syntactic fact, `res`: it looked every constant of
its subject up.  The other operations are arbitrary.
-/

namespace ConLeche

open Expr

/-- `ops` reduces heads as the pure checker does, and infers terms that resolve only. -/
class OpsW (ops : CheckerOps CheckM) : Prop where
  ex : ops.whnf = ConLeche.whnf .verified false
  res : ∀ {env : Env} {d : Nat} {e t : Expr}, ops.inferType env d e = .ok t →
    (∀ l ∈ e.fvarLeaves, Verify.Res env l.2) → Verify.Res env e
  resT : ∀ {env : Env} {d : Nat} {e t : Expr}, ops.hasType env d e t = .ok true →
    (∀ l ∈ e.fvarLeaves, Verify.Res env l.2) → Verify.Res env e

/-- A pure `hasType` is an inference and a comparison. -/
theorem pureOps_hasType_inv {mode : CheckMode} {env : Env} {d : Nat} {e t : Expr} {b : Bool}
    (h : (pureOps mode).hasType env d e t = .ok b) :
    ∃ ta, (pureOps mode).inferType env d e = .ok ta ∧ (pureOps mode).isDefEq env d ta t = .ok b :=
  exceptBind_ok h

/-- A pure `eqTyped`: both sides inferred, their types equal, and they equal. -/
theorem pureOps_eqTyped_inv {mode : CheckMode} {env : Env} {d : Nat} {a b : Expr}
    (h : (pureOps mode).eqTyped env d a b = .ok true) :
    ∃ ta tb, (pureOps mode).inferType env d a = .ok ta ∧ (pureOps mode).inferType env d b = .ok tb ∧
      (pureOps mode).isDefEq env d ta tb = .ok true ∧ (pureOps mode).isDefEq env d a b = .ok true := by
  obtain ⟨ta, hta, h⟩ := exceptBind_ok h
  obtain ⟨tb, htb, h⟩ := exceptBind_ok h
  obtain ⟨x, hx, h⟩ := exceptBind_ok h
  cases x with
  | false => simp [pure, Except.pure] at h
  | true => exact ⟨ta, tb, hta, htb, hx, h⟩

instance : OpsW (pureOps .verified) :=
  ⟨rfl, fun h hl => infer_res (Rules.inferTypeCore_bridge h) rfl hl, fun h hl => by
    obtain ⟨ta, hta, -⟩ := pureOps_hasType_inv h
    exact infer_res (Rules.inferTypeCore_bridge hta) rfl hl⟩

variable {ops : CheckerOps CheckM} [hWO : OpsW ops] {env : Env} {d : Nat} {e w : Expr}

theorem OpsW.pure (h : ops.whnf env d e = .ok w) :
    ConLeche.whnf .verified false env d e = .ok w := by
  rw [← hWO.ex]; exact h

theorem OpsW.wscoped (henv : EnvWF env) (h : ops.whnf env d e = .ok w) (hw : WScoped d e) :
    WScoped d w := by
  have h := OpsW.pure h
  exact whnf_WScoped henv h hw

theorem OpsW.leaves (henv : EnvWF env) (h : ops.whnf env d e = .ok w) :
    ∀ l ∈ w.fvarLeaves, l ∈ e.fvarLeaves := by
  have h := OpsW.pure h
  exact whnf_fvarLeaves henv h

theorem OpsW.loose (henv : EnvWF env) (h : ops.whnf env d e = .ok w)
    (hb : e.looseBVarsBounded 0 = true) : w.looseBVarsBounded 0 = true := by
  have h := OpsW.pure h
  exact whnf_looseBVars henv h hb

theorem OpsW.whnfTelescope_eq :
    ∀ (n i : Nat) (e : Expr),
      whnfTelescope ops env i n e = whnfTelescope (pureOps .verified) env i n e
  | 0, i, e => by
    unfold whnfTelescope
    rw [show ops.whnf = (pureOps .verified).whnf from hWO.ex]
  | n + 1, i, e => by
    unfold whnfTelescope
    rw [show ops.whnf = (pureOps .verified).whnf from hWO.ex]
    refine bind_congr fun w => ?_
    cases w <;> try rfl
    simp only [OpsW.whnfTelescope_eq n]

/-- A family's telescope reads the operations through `whnf` alone. -/
theorem OpsW.familyTelescope_eq {cv : ConstantVal} {caps : IndCaps} :
    familyTelescope ops env cv caps = familyTelescope (pureOps .verified) env cv caps := by
  unfold familyTelescope reducedFormer
  rw [OpsW.whnfTelescope_eq]

/-- So does a container key's instantiated type. -/
theorem OpsW.nestInstType_eq {ctx : NestCtx} {hi : Nat} {key : NestKey} :
    nestInstType ctx ops env hi key = nestInstType ctx (pureOps .verified) env hi key := by
  unfold nestInstType
  simp only [OpsW.familyTelescope_eq]

/-- **Every argument of a checked spine was checked at a type.** -/
theorem checkSpineAt_infer {ops : CheckerOps CheckM} {env : Env} {d : Nat} :
    ∀ {ds : List Expr} {T : Expr}, checkSpineAt ops env d T ds = .ok () →
      ∀ a ∈ ds, ∃ ta, ops.hasType env d a ta = .ok true
  | [], _, _ => fun _ h => nomatch h
  | a :: as, T, h => by
    unfold checkSpineAt at h
    split at h
    · obtain ⟨b, hb, h⟩ := exceptBind_ok h
      cases b with
      | false => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | true =>
        simp only [↓reduceIte] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hb⟩
        · exact checkSpineAt_infer h x hx
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **A checked spine's arguments resolve** where their leaves' types do. -/
theorem OpsW.spine_res {ds : List Expr} {T : Expr} (h : checkSpineAt ops env d T ds = .ok ())
    (hl : ∀ a ∈ ds, ∀ l ∈ a.fvarLeaves, Verify.Res env l.2) : ∀ a ∈ ds, Verify.Res env a :=
  fun a ha => by
    obtain ⟨ta, hta⟩ := checkSpineAt_infer h a ha
    exact hWO.resT hta (hl a ha)

end ConLeche
