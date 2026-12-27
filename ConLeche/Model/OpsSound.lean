module

public import ConLeche.Model.Capstone
public import ConLeche.Model.Rules.Motive
import ConLeche.Model.Rules.Sound
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.ExceptBind
import ConLeche.Model.Rules.CertsSound
import ConLeche.Verify.Inductives.RecCheckScope
import ConLeche.Verify.Inductives.InferRes
public import ConLeche.Verify.Inductives.OpsW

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
`ops` with `[OpsSoundAt V ops env₀ M₀]` is used at `pureOps .verified` unchanged.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level CheckerOps CheckM pureOps ρ₀)
open ConLeche.Verify (Res EnvExt)
open ConLeche.Model.Rules (InferSemFull RedSem DefEqSem CertsFSem)

universe w

/-- **The contract of a record** (see the module docstring), at whatever environment the
operation was asked.

* `infer` — consumed wherever a run of `inferType` is read (`checkConstantVal`'s type slot, the
  field and index sorts, the constructor and recursor types).
* `defeq` — consumed at the declared-former comparison, official's parameter agreement, the
  recursor comparisons.
* `ensureSort` — consumed after every `infer` of a type.
* `spineExt` — a container key is checked at the formers' environment and read at the model of
  the constructors': the check's row holds at the models of every extension.

The head reduction is the pure checker's (`OpsW`), so its row is a theorem (`OpsSoundAt.whnf`). -/
class OpsSoundAt (V : Type w) [SetTheory V] (ops : CheckerOps CheckM) (env₀ : Env)
    (M₀ : Name → List Nat → V) : Prop where
  infer : ∀ {env : Env} {d : Nat} {e t : Expr}, ops.inferType env d e = .ok t →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, InferSemFull m.M φ d e t
  defeq : ∀ {env : Env} {d : Nat} {a b : Expr}, ops.isDefEq env d a b = .ok true →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, DefEqSem m.M φ d a b
  ensureSort : ∀ {env : Env} {d : Nat} {t : Expr} {u : Level}, ops.ensureSort env d t = .ok u →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, RedSem m.M φ d t (.sort u)
  /-- an inferred subject has no loose bound variable -/
  inferBv : ∀ {env : Env} {d : Nat} {e t : Expr}, ops.inferType env d e = .ok t →
    e.looseBVarsBounded 0 = true
  spineExt : ∀ {env₁ env : Env} {d : Nat} {ds : List Expr} {T : Expr}, EnvExt env₁ env →
    Res env₁ T → (∀ a ∈ ds, Res env₁ a) → ConLeche.checkSpineAt ops env₁ d T ds = .ok () →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, CertsFSem m.M φ d T ds

variable {V : Type w} [SetTheory V]

/-- The head reduction's row: the pure checker's. -/
theorem OpsSoundAt.whnf {ops : CheckerOps CheckM} [ConLeche.OpsW ops] {env : Env} {d : Nat}
    {e e' : Expr} (h : ops.whnf env d e = .ok e') (m : EnvModel V env) (hoff : OffBase env m.M)
    (φ : Name → Nat) : RedSem m.M φ d e e' := by
  have h := ConLeche.OpsW.pure h
  exact Rules.red_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.whnf_bridge h)

/-- **A checked spine, on values**: the arguments are graded and fit the telescope. -/
theorem checkSpineAt_rows {ops : CheckerOps CheckM} {env : Env} {M : Name → List Nat → V}
    {φ : Name → Nat} {d : Nat}
    (hI : ∀ {e t : Expr}, ops.inferType env d e = .ok t → InferSemFull M φ d e t)
    (hD : ∀ {a b : Expr}, ops.isDefEq env d a b = .ok true → DefEqSem M φ d a b) :
    ∀ {ds : List Expr} {T : Expr}, ConLeche.checkSpineAt ops env d T ds = .ok () →
      CertsFSem M φ d T ds
  | [], _, _ => ConLeche.Model.Rules.CertsF.nil_sound
  | a :: as, T, h => by
    unfold ConLeche.checkSpineAt at h
    split at h
    · obtain ⟨ta, hta, h⟩ := ConLeche.exceptBind_ok h
      obtain ⟨b, hb, h⟩ := ConLeche.exceptBind_ok h
      cases b with
      | false => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | true =>
        simp only [↓reduceIte] at h
        exact ConLeche.Model.Rules.CertsF.cert_sound (hI hta) (hD hb) (checkSpineAt_rows hI hD h)
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **con-leche's own operations satisfy the contract**, at every environment and every model:
the run bridged to a derivation of the rules relation, and the relation's soundness. -/
instance pureOps_soundAt {env₀ : Env} {M₀ : Name → List Nat → V} :
    OpsSoundAt V (pureOps .verified) env₀ M₀ where
  infer h m _ hoff φ :=
    Rules.infer_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.inferTypeCore_bridge h)
  defeq h m _ hoff φ :=
    Rules.defeq_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.isDefEqCore_bridge h)
  ensureSort h m _ hoff φ :=
    Rules.red_sound m (rulesInputsS_of m hoff φ)
      (ConLeche.Rules.whnf_bridge (ConLeche.ensureSortCore_inv h))
  inferBv h := ConLeche.infer_full_bvarClosed (ConLeche.Rules.inferTypeCore_bridge h)
  spineExt hx hT hds h m _ hoff φ :=
    checkSpineAt_rows
      (fun h => Rules.infer_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.inferTypeCore_bridge h))
      (fun h => Rules.defeq_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.isDefEqCore_bridge h))
      ((ConLeche.checkSpineAt_ext hx _ _ hT hds).trans h)

/-! ## The rows a model step reads, from the contract -/

variable {ops : CheckerOps CheckM} {env₀ env : Env} {M₀ : Name → List Nat → V}

/-- **The four rows at one environment, valuation and level assignment**: what the model tier
carries of the contract once the model is fixed. -/
structure OpsClaims (ops : CheckerOps CheckM) (env : Env) (M : Name → List Nat → V)
    (φ : Name → Nat) : Prop where
  infer : ∀ {d : Nat} {e t : Expr}, ops.inferType env d e = .ok t → InferSemFull M φ d e t
  whnf : ∀ {d : Nat} {e e' : Expr}, ops.whnf env d e = .ok e' → RedSem M φ d e e'
  defeq : ∀ {d : Nat} {a b : Expr}, ops.isDefEq env d a b = .ok true → DefEqSem M φ d a b
  ensureSort : ∀ {d : Nat} {t : Expr} {u : Level}, ops.ensureSort env d t = .ok u →
    RedSem M φ d t (.sort u)
  inferBv : ∀ {d : Nat} {e t : Expr}, ops.inferType env d e = .ok t →
    e.looseBVarsBounded 0 = true

/-- The contract at a model that extends the pre-record valuation. -/
theorem opsClaims [ConLeche.OpsW ops] [hs : OpsSoundAt V ops env₀ M₀] (m : EnvModel V env)
    (hag : AgreeOn env₀ M₀ m.M) (hoff : OffBase env m.M) (φ : Name → Nat) :
    OpsClaims ops env m.M φ where
  infer h := hs.infer h m hag hoff φ
  whnf h := OpsSoundAt.whnf h m hoff φ
  defeq h := hs.defeq h m hag hoff φ
  ensureSort h := hs.ensureSort h m hag hoff φ
  inferBv h := hs.inferBv h

/-- **What a model of an environment gives a block's proof**: the unstored names are the base's,
and the operations' answers at the environment are the four rows. -/
structure OpsAt (ops : CheckerOps CheckM) (env : Env) (M : Name → List Nat → V) : Prop where
  off : OffBase env M
  cl : ∀ φ : Name → Nat, OpsClaims ops env M φ
  sub : ∀ {env₁ : Env} {d : Nat} {ds : List Expr} {T : Expr}, EnvExt env₁ env →
    Res env₁ T → (∀ a ∈ ds, Res env₁ a) → ConLeche.checkSpineAt ops env₁ d T ds = .ok () →
      ∀ φ : Name → Nat, CertsFSem M φ d T ds

instance {env : Env} {M : Name → List Nat → V} : CoeOut (OpsAt ops env M) (OffBase env M) :=
  ⟨OpsAt.off⟩

/-- The contract at a model that extends the pre-record valuation, as one fact. -/
theorem opsAt [ConLeche.OpsW ops] [hs : OpsSoundAt V ops env₀ M₀] (m : EnvModel V env)
    (hag : AgreeOn env₀ M₀ m.M) (hoff : OffBase env m.M) : OpsAt ops env m.M :=
  ⟨hoff, fun φ => opsClaims m hag hoff φ, fun hx hT hds h φ => hs.spineExt hx hT hds h m hag hoff φ⟩

/-- **The sort row at a depth**: a framed subject whose inferred type is ensured a sort is graded
and lies in that sort's universe, at every valuation placing its leaves. -/
theorem sortRowAtF {E : Env} {M : Name → List Nat → V} {φ : Name → Nat}
    (hcl : OpsClaims ops E M φ) {d : Nat} {ty stype : Expr} {u : Level}
    (hst : ops.inferType E d ty = .ok stype) (hens : ops.ensureSort E d stype = .ok u)
    (hf : Frame d ty) (σ : Nat → V) (hσ : FvarsOk M φ σ ty) :
    WellDenoted M φ σ ρ₀ ty ∧ eval M φ σ ρ₀ ty ∈ˢ (univ (u.eval φ) : V) := by
  obtain ⟨hfs, hsub, hsem⟩ := hcl.infer hst hf
  obtain ⟨hwd, hgs, hm⟩ := hsem σ hσ
  have heq := ((hcl.ensureSort hens hfs).2.2 σ (hσ.of_subset hsub) hgs.1 hgs.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, hm⟩

/-- **The sort row at a depth**, from the contract: a framed subject whose inferred type is
ensured a sort is graded and lies in that sort's universe, at every valuation placing its
leaves. -/
theorem OpsSoundAt.sortRow [hs : OpsSoundAt V ops env₀ M₀] (m : EnvModel V env)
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
