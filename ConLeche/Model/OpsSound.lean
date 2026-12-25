module

public import ConLeche.Model.Capstone
public import ConLeche.Model.Rules.Motive
import ConLeche.Model.Rules.Sound
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.InferLemmas

public section

/-!
# The semantic contract of an operations record (fork pilot, `ops-sound`)

`checkDecl` is written once over `CheckerOps m`; its soundness proof is stated at
`pureOps .verified`.  `OpsSoundAt` is what the MODEL half of that proof may assume of an
arbitrary `ops : CheckerOps CheckM` instead: each successful answer is the semantic row of the
rules tier (`Model/Rules/Motive.lean`) — `InferSemFull`, `RedSem`, `DefEqSem` — at every model
of the environment the operation was asked at that extends a given valuation of the
environment before the record.

* The rows carry their own syntactic half (`Frame d t ∧ LeavesSub t e` for a result `t` of a
  framed subject `e`), so no separate "the result is scoped / adds no leaf" field is needed.
* Nothing here speaks of HOW an answer was computed: no inversion of a run into runs on
  subterms, no equation of an operation at a syntactic shape.
* `env₀`, `M₀`: the environment and valuation before the record.  The claims are made at the
  models `m` of the asked environment `env` with `AgreeOn env₀ M₀ m.M` and `OffBase env m.M`.
  For `pureOps` they hold at every model (`pureOps_soundAt`); a stateful engine whose tables
  are good at `M₀` proves them at exactly these models (its invariant moves along a growth of
  the environment and an agreement of valuations).

`pureOps_soundAt` is an INSTANCE, so that a statement generalised from `pureOps .verified` to
`ops` with `[OpsSoundAt V ops env₀ M₀ env]` is used at `pureOps .verified` unchanged.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level CheckerOps CheckM pureOps ρ₀)
open ConLeche.Model.Rules (InferSemFull RedSem DefEqSem)

universe w

/-- **The contract at one environment** (see the module docstring).

* `infer` — consumed wherever a run of `inferType` is read (`checkConstantVal`'s type slot, the
  field and index sorts, the constructor and recursor types).  Engine: `InferAt` of
  `inferNPCheckS_sound` (`EngineS.inferN`, `TClaim … (.val t)`).
* `whnf` — consumed by the positivity walk and the class reader.  Engine: `RedAt` of
  `machineS_sound`.
* `defeq` — consumed at the declared-former comparison, official's parameter agreement, the
  recursor comparisons.  Engine: `ConvAt` of `convS_sound`.
* `ensureSort` — consumed after every `infer` of a type.  Engine: `whnf` (`RedAt`) followed by
  the run-time test "the result is a sort", which is how `ensure_sort` is written. -/
class OpsSoundAt (V : Type w) [SetTheory V] (ops : CheckerOps CheckM) (env₀ : Env)
    (M₀ : Name → List Nat → V) (env : Env) : Prop where
  infer : ∀ {d : Nat} {e t : Expr}, ops.inferType env d e = .ok t →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, InferSemFull m.M φ d e t
  whnf : ∀ {d : Nat} {e e' : Expr}, ops.whnf env d e = .ok e' →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, RedSem m.M φ d e e'
  defeq : ∀ {d : Nat} {a b : Expr}, ops.isDefEq env d a b = .ok true →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, DefEqSem m.M φ d a b
  ensureSort : ∀ {d : Nat} {t : Expr} {u : Level}, ops.ensureSort env d t = .ok u →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, RedSem m.M φ d t (.sort u)

/-- **The contract over the environments of a record**: `E` holds of every environment the
record's checker passes to an operation (for a uniform block: `env`, `env₁`, `env_C`, `env_R`). -/
@[expose] def OpsSound (V : Type w) [SetTheory V] (ops : CheckerOps CheckM) (env₀ : Env)
    (M₀ : Name → List Nat → V) (E : Env → Prop) : Prop :=
  ∀ env, E env → OpsSoundAt V ops env₀ M₀ env

variable {V : Type w} [SetTheory V]

/-- **con-leche's own operations satisfy the contract**, at every environment and every model:
the run bridged to a derivation of the rules relation, and the relation's soundness. -/
instance pureOps_soundAt {env₀ : Env} {M₀ : Name → List Nat → V} {env : Env} :
    OpsSoundAt V (pureOps .verified) env₀ M₀ env where
  infer h m _ hoff φ :=
    Rules.infer_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.inferTypeCore_bridge h)
  whnf h m _ hoff φ :=
    Rules.red_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.whnf_bridge h)
  defeq h m _ hoff φ :=
    Rules.defeq_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.isDefEqCore_bridge h)
  ensureSort h m _ hoff φ :=
    Rules.red_sound m (rulesInputsS_of m hoff φ)
      (ConLeche.Rules.whnf_bridge (ConLeche.ensureSortCore_inv h))

/-- `pureOps_soundAt` over any family of environments. -/
theorem pureOps_sound {env₀ : Env} {M₀ : Name → List Nat → V} (E : Env → Prop) :
    OpsSound V (pureOps .verified) env₀ M₀ E :=
  fun _ _ => pureOps_soundAt

/-! ## The rows a model step reads, from the contract -/

variable {ops : CheckerOps CheckM} {env₀ env : Env} {M₀ : Name → List Nat → V}

/-- **The sort row at a depth**, from the contract: a framed subject whose inferred type is
ensured a sort is graded and lies in that sort's universe, at every valuation placing its
leaves. -/
theorem OpsSoundAt.sortRow [hs : OpsSoundAt V ops env₀ M₀ env] (m : EnvModel V env)
    (hag : AgreeOn env₀ M₀ m.M) (hoff : OffBase env m.M) (φ : Name → Nat) {d : Nat}
    {ty stype : Expr} {u : Level} (hst : ops.inferType env d ty = .ok stype)
    (hens : ops.ensureSort env d stype = .ok u) (hf : Frame d ty) (σ : Nat → V)
    (hσ : FvarsOk m.M φ σ ty) :
    WellDenoted m.M φ σ ρ₀ ty ∧ eval m.M φ σ ρ₀ ty ∈ˢ (univ (u.eval φ) : V) := by
  obtain ⟨hfs, hsub, hsem⟩ := hs.infer hst m hag hoff φ hf
  obtain ⟨hwd, hgs, hm⟩ := hsem σ hσ
  have heq := ((hs.ensureSort hens m hag hoff φ hfs).2.2 σ (hσ.of_subset hsub) hgs.1
    hgs.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, hm⟩

end ConLeche.Model
