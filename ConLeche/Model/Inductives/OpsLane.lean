module

public import ConLeche.Model.OpsSound
public import ConLeche.Model.Inductives.GenFrame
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
  stored type's grading peels to it (`wdOpen_of_WDTy_closeTelescope`, `wdOpen_dom_at`); the
  lane already does this, with no run.
* **A piece behind a binder whose domain may be empty at the consumer's valuation** (an `ih`
  binder behind the earlier `ih` binders; the minor premise's conclusion; the major behind the
  index binders): peeling stops there (`WD_forallE_of_not_mem`: a `∀` over an empty type is
  graded whatever its body).  The piece needs a row of its own, hence a query:
  `Ops.sortRowAt` turns the query's two answers into the row, and the model lemma takes the
  row as a hypothesis (`genIhTy_graded_of_row`, `Ops.genIhTy_graded`).
* **The fit of a spine's arguments to the head's telescope** (`fitsS_of_inferSpine`): the
  grading of the spine does not give it where the head is a proof
  (`WD_mkAppN_of_head_pt`).  It comes from the per-argument queries of `checkSpineAt`, which
  the checker's text already makes at a class's key: `Ops.checkSpineAt_sem`,
  `Ops.fitsS_of_checkSpineAt`.
* **A run moved to another depth** (`inferTypeCore_depth_inv`): a row holds at every larger
  depth (`Ops.inferRow_depth`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level CheckerOps CheckM BVarIdx push ρ₀ σ₀ ClassGen
  ClassGenScoped ClassCtor classGenRecTy classGenRule openPisAtFvars closeTelescope ScB)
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

namespace Ops

variable {ops : CheckerOps CheckM} {env₀ env : Env} {M₀ : Name → List Nat → V}

/-! ## Rows from queries -/

/-- **The sort row of a queried type** (`sortRowAt`, `GenFrame.lean`, over any operations
record): a framed subject whose inferred type is ensured a sort is a graded type at every
valuation placing its leaves. -/
theorem sortRowAt [OpsSoundAt V ops env₀ M₀ env] (m : EnvModel V env)
    (hag : AgreeOn env₀ M₀ m.M) (hoff : OffBase env m.M) (φ : Name → Nat) {d : Nat}
    {e t : Expr} {u : Level} (hinf : ops.inferType env d e = .ok t)
    (hens : ops.ensureSort env d t = .ok u) (hf : Frame d e) {σ : Nat → V}
    (hσ : FvarsOk m.M φ σ e) : WellDenotedTy m.M φ σ ρ₀ e := by
  obtain ⟨hwd, hm⟩ := OpsSoundAt.sortRow m hag hoff φ hinf hens hf σ hσ
  exact ⟨hwd, IsTy_of_mem_univ hm⟩

/-- **A row holds at every larger depth** (in place of `inferTypeCore_depth_inv`): the depth
of a row only bounds the subject's free variables. -/
theorem inferRow_depth {M : Name → List Nat → V} {φ : Name → Nat} {d d' : Nat} {e t : Expr}
    (hrow : InferSemFull M φ d e t) (hle : d ≤ d') (hf : Frame d e) :
    InferSemFull M φ d' e t := fun _ => by
  obtain ⟨hft, hsub, hsem⟩ := hrow hf
  exact ⟨⟨ConLeche.Expr.WScoped.mono hle hft.1, hft.2⟩, hsub, hsem⟩

/-! ## The spine kit: the arguments of a checked spine fit the telescope -/

/-- **`checkSpineAt` over any operations record, on values**: each argument's inferred type is
compared with its binder's domain, so the two rows per argument are the certificate motive
`CertsFSem` (`CertsF.cert_sound`); `checkSpineAt_certs` with `certsF_sound` is this at
`pureOps`. -/
theorem checkSpineAt_sem [hs : OpsSoundAt V ops env₀ M₀ env] (m : EnvModel V env)
    (hag : AgreeOn env₀ M₀ m.M) (hoff : OffBase env m.M) (φ : Name → Nat) {d : Nat} :
    ∀ {ds : List Expr} {T : Expr}, ConLeche.checkSpineAt ops env d T ds = .ok () →
      CertsFSem m.M φ d T ds
  | [], _, _ => Rules.CertsF.nil_sound
  | a :: as, T, h => by
    unfold ConLeche.checkSpineAt at h
    split at h
    · obtain ⟨ta, hta, h⟩ := ConLeche.exceptBind_ok h
      obtain ⟨b, hb, h⟩ := ConLeche.exceptBind_ok h
      cases b with
      | false => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | true =>
        simp only [↓reduceIte] at h
        exact Rules.CertsF.cert_sound (hs.infer hta m hag hoff φ) (hs.defeq hb m hag hoff φ)
          (checkSpineAt_sem m hag hoff φ h)
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **The arguments of a checked spine are graded and fit the telescope** — what
`fitsS_of_inferSpine` derived from the inference of the applied spine and of its head.  Here
the head's type `T` is given (the constructor's or the family's stored type at the levels) and
the spine was checked against it argument by argument. -/
theorem fitsS_of_checkSpineAt [OpsSoundAt V ops env₀ M₀ env] (m : EnvModel V env)
    (hag : AgreeOn env₀ M₀ m.M) (hoff : OffBase env m.M) (φ : Name → Nat) {d : Nat}
    {ds : List Expr} {T : Expr} (h : ConLeche.checkSpineAt ops env d T ds = .ok ())
    (hfT : Frame d T) (hds : ∀ x ∈ ds, Frame d x)
    (hsp : (T.stripPis ds.length).isSome = true) (σ : Nat → V) (hσT : FvarsOk m.M φ σ T)
    (hσ : ∀ x ∈ ds, FvarsOk m.M φ σ x) (hwT : WellDenoted m.M φ σ ρ₀ T) :
    (∀ x ∈ ds, WellDenoted m.M φ σ ρ₀ x) ∧
      FitsS (evalTele m.M φ σ ds.length ρ₀ T) (ds.map (eval m.M φ σ ρ₀)) := by
  obtain ⟨hwd, hpeel⟩ := checkSpineAt_sem m hag hoff φ h hfT hds σ hσT hσ hwT
  exact ⟨hwd, Rules.fitsS_of_peelFit ds (fun a ha => (hds a ha).2.1) hsp hpeel⟩

/-! ## The `ih` binders: one query each -/

/-- **Every `ih` binder type of the generated rule is a graded type at every frame fit, over
any operations record** (`genIhTy_graded`): the stored type's grading (from its own check,
through the contract) and, per `ih` binder, the two answers of the query at its opener. -/
theorem genIhTy_graded [OpsSoundAt V ops env₀ M₀ env] (m : EnvModel V env)
    (hag : AgreeOn env₀ M₀ m.M) (hoff : OffBase env m.M) (φ : Name → Nat)
    {g : ClassGen} (hg : ClassGenScoped g) {c0 : Nat} {T : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hTf : T.hasFvar = false) (hWT : WellDenotedTy m.M φ σ₀ ρ₀ T)
    {s cls : Nat} {C : Name} (hslot : genSlotOf g cls C = some s) {x : ClassCtor}
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs)
    (hQ : ∀ (xsO ys : List Expr) (restO rest2 : Expr) (n N : Nat),
      openPisAtFvars n T 0 = some (xsO, restO) →
      openPisAtFvars N (xsO.getD (g.nP + s) default).fvarTypeD g.pre.length = some (ys, rest2) →
      ∀ k, x.nF ≤ k → k < N → ∃ t u,
        ops.inferType env (g.pre.length + k) (ys.getD k default).fvarTypeD = .ok t ∧
        ops.ensureSort env (g.pre.length + k) t = .ok u) :
    ∀ xs fs, FitsS (openTele m.M φ ρ₀ σ₀ 0 g.pre) xs →
      FitsS (evalTele m.M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fs →
      ∀ (l : Nat) (q : Nat × Nat × Nat) (fvs ws bs idx : List Expr) (res : Expr),
        x.recs[l]? = some q →
        ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
        ConLeche.targetPiDomsWith fvs x.tyN = some ws →
        g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (bs, idx) →
        WellDenotedTy m.M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀
          (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
            (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) := by
  refine genIhTy_graded_of_row hg hT hmot0 hTf hWT hslot hx hxC hfind hrule ?_
  intro xsO ys restO rest2 n N hopT _ _ _ hop2 k hkF hk hFr σ hσ
  obtain ⟨t, u, hinf, hens⟩ := hQ xsO ys restO rest2 n N hopT hop2 k hkF hk
  exact sortRowAt m hag hoff φ hinf hens hFr hσ

end Ops

end ConLeche.Model
