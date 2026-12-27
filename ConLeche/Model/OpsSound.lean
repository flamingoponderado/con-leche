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

/-- **The row of a typing answer**: at a graded type, the subject is graded and a member. -/
@[expose] def HasTySem {V : Type w} [SetTheory V] (M : Name → List Nat → V) (φ : Name → Nat)
    (d : Nat) (a ty : Expr) : Prop :=
  Frame d a → Frame d ty →
  ∀ σ : Nat → V, FvarsOk M φ σ a → FvarsOk M φ σ ty → WellDenotedTy M φ σ ρ₀ ty →
    WellDenoted M φ σ ρ₀ a ∧ eval M φ σ ρ₀ a ∈ˢ eval M φ σ ρ₀ ty

/-- **The row of a typed equality**: both sides are graded, and equal. -/
@[expose] def EqTySem {V : Type w} [SetTheory V] (M : Name → List Nat → V) (φ : Name → Nat)
    (d : Nat) (a b : Expr) : Prop :=
  Frame d a → Frame d b →
  ∀ σ : Nat → V, FvarsOk M φ σ a → FvarsOk M φ σ b →
    WellDenoted M φ σ ρ₀ a ∧ WellDenoted M φ σ ρ₀ b ∧ eval M φ σ ρ₀ a = eval M φ σ ρ₀ b

/-- **The contract of a record** (see the module docstring), at whatever environment the
operation was asked.

* `infer` — consumed wherever a run of `inferType` is read (`checkConstantVal`'s type slot, the
  field and index sorts, the constructor and recursor types).
* `defeq` — consumed at the declared-former comparison, official's parameter agreement, the
  recursor comparisons.
* `hasType` — consumed at a container key's parameters.
* `eqTyped` — consumed at a stored rule against the generated one.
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
  hasType : ∀ {env : Env} {d : Nat} {a ty : Expr}, ops.hasType env d a ty = .ok true →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, HasTySem m.M φ d a ty
  eqTyped : ∀ {env : Env} {d : Nat} {a b : Expr}, ops.eqTyped env d a b = .ok true →
    ∀ m : EnvModel V env, AgreeOn env₀ M₀ m.M → OffBase env m.M →
      ∀ φ : Name → Nat, EqTySem m.M φ d a b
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

/-- An inference and a comparison of the types are a typing answer. -/
theorem HasTySem.of_infer {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a ta ty : Expr}
    (hi : InferSemFull M φ d a ta) (hd : DefEqSem M φ d ta ty) : HasTySem M φ d a ty := by
  intro hfa hft σ hσa hσt hty
  obtain ⟨hfta, hsub, hrow⟩ := hi hfa
  obtain ⟨hwa, hwta, hm⟩ := hrow σ hσa
  have heq := hd hfta hft σ (hσa.of_subset hsub) hσt hwta.1 hty.1 hwta.2.ne_pt hty.2.ne_pt
  exact ⟨hwa, heq ▸ hm⟩

/-- Two inferences, a comparison of the types and one of the terms are a typed equality: both
are members of one type. -/
theorem EqTySem.of_infer {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b ta tb : Expr}
    (ha : InferSemFull M φ d a ta) (hb : InferSemFull M φ d b tb) (ht : DefEqSem M φ d ta tb)
    (hd : DefEqSem M φ d a b) : EqTySem M φ d a b := by
  intro hfa hfb σ hσa hσb
  obtain ⟨hfta, hsa, hra⟩ := ha hfa
  obtain ⟨hftb, hsb, hrb⟩ := hb hfb
  obtain ⟨hwa, hwta, hma⟩ := hra σ hσa
  obtain ⟨hwb, hwtb, hmb⟩ := hrb σ hσb
  have hT := ht hfta hftb σ (hσa.of_subset hsa) (hσb.of_subset hsb) hwta.1 hwtb.1
    hwta.2.ne_pt hwtb.2.ne_pt
  exact ⟨hwa, hwb, IsTy.eq_of_ne_pt hwtb.2 (hT ▸ hma) hmb fun h1 h2 =>
    hd hfa hfb σ hσa hσb hwa hwb h1 h2⟩

/-- The certified slot of a spine, from a typing answer (as `CertsF.cert_sound`). -/
theorem certsF_cons_of_hasTy {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat}
    {ty body arg : Expr} {rest : List Expr} (ha : HasTySem M φ d arg ty)
    (hrest : CertsFSem M φ d (body.instantiate1 arg) rest) :
    CertsFSem M φ d (.forallE ty body) (arg :: rest) := by
  intro hfT hargs σ hσT hσa hwT
  have hfarg := hargs arg List.mem_cons_self
  have hσarg := hσa arg List.mem_cons_self
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Rules.Frame.binder (Or.inr rfl) hfT
  obtain ⟨hfbi, hsubbi⟩ := Rules.Frame.inst hwb hbb hLb hfarg
  have hσbi : FvarsOk M φ σ (body.instantiate1 arg) := fun l hl =>
    (hsubbi l hl).elim (fun h => hσT l (hsb l h)) (hσarg l)
  rw [WD_forallE] at hwT
  obtain ⟨hwty, hIty, hwbody, -⟩ := hwT
  obtain ⟨hokA, hmemA⟩ := ha hfarg hfty σ hσarg (hσT.of_subset hsty) ⟨hwty, hIty⟩
  obtain ⟨hgrest, hfit⟩ := hrest hfbi (fun x hx => hargs x (List.mem_cons_of_mem arg hx)) σ hσbi
    (fun x hx => hσa x (List.mem_cons_of_mem arg hx))
    ((WD_inst0 hfarg.2.1 body hokA).mpr (hwbody _ hmemA))
  refine ⟨fun x hx => ?_, hmemA, hfit⟩
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hokA
  · exact hgrest x hx'

/-- **A checked spine, on values**: the arguments are graded and fit the telescope. -/
theorem checkSpineAt_rows {ops : CheckerOps CheckM} {env : Env} {M : Name → List Nat → V}
    {φ : Name → Nat} {d : Nat}
    (hI : ∀ {a ty : Expr}, ops.hasType env d a ty = .ok true → HasTySem M φ d a ty) :
    ∀ {ds : List Expr} {T : Expr}, ConLeche.checkSpineAt ops env d T ds = .ok () →
      CertsFSem M φ d T ds
  | [], _, _ => ConLeche.Model.Rules.CertsF.nil_sound
  | a :: as, T, h => by
    unfold ConLeche.checkSpineAt at h
    split at h
    · obtain ⟨b, hb, h⟩ := ConLeche.exceptBind_ok h
      cases b with
      | false => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | true =>
        simp only [↓reduceIte] at h
        exact certsF_cons_of_hasTy (hI hb) (checkSpineAt_rows hI h)
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The pure typing answer's row. -/
theorem pureOps_hasTy {env : Env} {d : Nat} {a ty : Expr}
    (h : (pureOps .verified).hasType env d a ty = .ok true) (m : EnvModel V env)
    (hoff : OffBase env m.M) (φ : Name → Nat) : HasTySem m.M φ d a ty := by
  obtain ⟨ta, hta, hd⟩ := ConLeche.pureOps_hasType_inv h
  exact .of_infer (Rules.infer_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.inferTypeCore_bridge hta))
    (Rules.defeq_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.isDefEqCore_bridge hd))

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
  hasType h m _ hoff φ := pureOps_hasTy h m hoff φ
  eqTyped h m _ hoff φ := by
    obtain ⟨ta, tb, hta, htb, ht, hd⟩ := ConLeche.pureOps_eqTyped_inv h
    exact .of_infer
      (Rules.infer_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.inferTypeCore_bridge hta))
      (Rules.infer_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.inferTypeCore_bridge htb))
      (Rules.defeq_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.isDefEqCore_bridge ht))
      (Rules.defeq_sound m (rulesInputsS_of m hoff φ) (ConLeche.Rules.isDefEqCore_bridge hd))
  inferBv h := ConLeche.infer_full_bvarClosed (ConLeche.Rules.inferTypeCore_bridge h)
  spineExt hx hT hds h m _ hoff φ :=
    checkSpineAt_rows (fun h => pureOps_hasTy h m hoff φ)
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
  hasType : ∀ {d : Nat} {a ty : Expr}, ops.hasType env d a ty = .ok true → HasTySem M φ d a ty
  eqTyped : ∀ {d : Nat} {a b : Expr}, ops.eqTyped env d a b = .ok true → EqTySem M φ d a b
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
  hasType h := hs.hasType h m hag hoff φ
  eqTyped h := hs.eqTyped h m hag hoff φ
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
