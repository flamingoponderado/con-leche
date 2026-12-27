module

public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.ClassGenSyntax
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.Rules.Defs
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Deep

public section

/-!
# What the recursor stage reads of the inference of a generated recursor type

`classConstOk` infers the generated type `T` as a whole; the model of the recursor stage reads
the answers on pieces of it, at the frames of their own openers.  `TyLane ops env nP P T` lists
them (`nP`: the number of parameters; `P`: the length of the rule prefix, i.e. of the
parameters, motives and minor premises).  Both are about a MINOR PREMISE: a prefix domain past
the parameters that ends in an application to a constructor application.

* `minor`: every binder of a minor premise, opened at depth `P` (the fields and the `ih`s), is
  inferred and its type ensured a sort;
* `spine`: the parameter spine of the constructor in a minor premise's conclusion is
  checked argument by argument (`SpineRow`) against the constructor's stored type.

At con-leche's own operations both follow by inverting the one inference
(`tyLane_pure`); any other operations record supplies them by its own queries.
-/

namespace ConLeche

/-- A domain, inferred, its type ensured a sort. -/
@[expose] def DomOk (ops : CheckerOps CheckM) (env : Env) (d : Nat) (e : Expr) : Prop :=
  ∃ t u, ops.inferType env d e = .ok t ∧ ops.ensureSort env d t = .ok u

/-- **A spine checked against a telescope**: per argument, it has the binder's domain for a type
(by the operations, or its inferred type is derivably equal to it: con-leche's own comparison at
an application may run in its eager mode). -/
@[expose] def SpineRow (ops : CheckerOps CheckM) (env : Env) (d : Nat) : Expr → List Expr → Prop
  | _, [] => True
  | .forallE ty body, a :: as =>
    (ops.hasType env d a ty = .ok true ∨
      ∃ ta, ops.inferType env d a = .ok ta ∧ Rules.DefEq env d ta ty) ∧
      SpineRow ops env d (body.instantiate1 a) as
  | _, _ :: _ => False

/-- **The pieces of a generated recursor type the model reads** (see the module docstring). -/
structure TyLane (ops : CheckerOps CheckM) (env : Env) (nP P : Nat) (T : Expr) : Prop where
  minor : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
    ∀ k, k < n → nP ≤ k → k < P → ∀ {N : Nat} {ys : List Expr} {r1 : Expr} {C : Name}
      {us : List Level} {as : List Expr},
      openPisAtFvars N (fvs.getD k default).fvarTypeD P =
        some (ys, .app r1 (Expr.mkAppN (.const C us) as)) →
      ∀ i, i < N → DomOk ops env (P + i) (ys.getD i default).fvarTypeD
  spine : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
    ∀ k, k < n → nP ≤ k → k < P → ∀ {N : Nat} {ys : List Expr} {r1 : Expr} {C : Name}
      {us : List Level} {ds bs : List Expr},
      openPisAtFvars N (fvs.getD k default).fvarTypeD P =
        some (ys, .app r1 (Expr.mkAppN (Expr.mkAppN (.const C us) ds) bs)) →
      ∃ ci, env.find? C = some ci ∧ us.length = ci.toConstantVal.levelParams.length ∧
        ((ci.toConstantVal.type.stripPis ds.length).isSome = true →
          SpineRow ops env (P + N)
            (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) ds)

/-! ## The two, at the pure operations -/

/-- **A successful inference of a telescope infers every opened domain** at its depth, its type
a sort. -/
theorem infer_openPis_dom {env : Env} :
    ∀ (n : Nat) {d : Nat} {e s : Expr} {fvs : List Expr} {o : Expr},
      openPisAtFvars n e d = some (fvs, o) →
      inferTypeCore .verified false env d e = .ok s →
      ∀ k, k < n → DomOk (pureOps .verified) env (d + k) (fvs.getD k default).fvarTypeD
  | 0, _, _, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, d, e, s, fvs, o, hop, hinf, k, hk => by
    match e, hop with
    | .forallE ty bd, hop =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, -⟩ := hop
        cases k with
        | zero =>
          have h := hinf
          rw [inferTypeCore_forallE_eq] at h
          obtain ⟨tty, htty, h⟩ := exceptBind_ok h
          obtain ⟨w0, hw0, h⟩ := exceptBind_ok h
          cases w0 with
          | sort u =>
            refine ⟨tty, u, by simpa [Expr.fvarTypeD] using show (pureOps .verified).inferType env d ty = _ from htty, ?_⟩
            show ensureSortCore .verified false env (d + 0) tty = .ok u
            rw [Nat.add_zero, ensureSortCore_eq]
            show (whnf .verified false env d tty >>= fun w => _) = _
            rw [hw0]
            rfl
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
        | succ k =>
          obtain ⟨-, -, bt₁, hbt₁, -, -⟩ := inferTypeCore_forallE_peel hinf
          have ih := infer_openPis_dom n hop' hbt₁ k (by omega)
          rw [show d + (k + 1) = d + 1 + k by omega]; simpa using ih
      · exact nomatch hop
    | .bvar _, hop | .fvar _ _, hop | .sort _, hop | .const _ _, hop | .app _ _, hop
    | .lam _ _, hop | .letE _ _ _, hop | .lit _, hop | .proj _ _ _, hop =>
      simp [openPisAtFvars] at hop

/-- **An inferred application spine passes the spine check** against its head's inferred type,
where that shows a Π-prefix as long as the spine. -/
theorem spineRow_of_infer {env : Env} {d : Nat} :
    ∀ (as : List Expr) {f tf t : Expr},
      inferTypeCore .verified false env d (Expr.mkAppN f as) = .ok t →
      inferTypeCore .verified false env d f = .ok tf →
      (tf.stripPis as.length).isSome = true →
      SpineRow (pureOps .verified) env d tf as
  | [], _, tf, _, _, _, _ => by unfold SpineRow; trivial
  | a :: as, f, tf, t, hinf, htf, hsp => by
    have hinf' : inferTypeCore .verified false env d (Expr.mkAppN (.app f a) as) = .ok t := hinf
    obtain ⟨tfa, htfa⟩ := inferTypeCore_mkAppN_fn_inv as (f := .app f a) hinf'
    obtain ⟨tf', ty', body', hf', hw, rfl, ta, hta, hde⟩ := inferTypeCore_app_inv' htfa
    obtain rfl : tf' = tf := Except.ok.inj (hf'.symm.trans htf)
    obtain ⟨dom, bd, rfl⟩ : ∃ dom bd, tf' = .forallE dom bd := by
      cases tf' with
      | forallE dom bd => exact ⟨dom, bd, rfl⟩
      | _ => simp [Expr.stripPis] at hsp
    obtain ⟨rfl, rfl⟩ := Expr.forallE.inj (whnf_forallE_eq hw).symm
    have hsp0 : (bd.stripPis as.length).isSome = true := by
      simpa [Expr.stripPis] using hsp
    exact ⟨.inr ⟨ta, hta, (Rules.bridgeAt env _).2.2.1 hde⟩,
      spineRow_of_infer as hinf' htfa (Expr.stripPis_instantiate1_isSome _ 0 hsp0)⟩

/-- **The inference of a closed type gives the two pieces**, at con-leche's own operations. -/
theorem tyLane_pure {env : Env} (hwf : EnvWF env) {nP P : Nat} {T S : Expr}
    (hinf : inferTypeCore .verified false env 0 T = .ok S) (hT : ScB 0 T) :
    TyLane (pureOps .verified) env nP P T := by
  have hdom : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
      ∀ k, k < n → DomOk (pureOps .verified) env k (fvs.getD k default).fvarTypeD := by
    intro n fvs o hop k hk
    have := infer_openPis_dom n hop hinf k hk
    rwa [Nat.zero_add] at this
  -- a prefix domain, inferred at the depth of the rule prefix
  have hat : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
      ∀ k, k < n → k < P → ∃ t,
        inferTypeCore .verified false env P (fvs.getD k default).fvarTypeD = .ok t ∧
        ScB P (fvs.getD k default).fvarTypeD := by
    intro n fvs o hop k hk hP
    obtain ⟨t, -, ht, -⟩ := hdom hop k hk
    obtain ⟨hl, hs, -⟩ := ScB.openPis hop hT
    have hkl : k < fvs.length := by omega
    obtain ⟨ty, hye, hty⟩ := hs k _ (List.getElem?_eq_getElem hkl)
    have hty : ScB k ty := by simpa using hty
    have hD : ScB k (fvs.getD k default).fvarTypeD := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some, hye]
      exact hty
    refine ⟨t, ?_, hD.mono (by omega)⟩
    rw [inferTypeCore_depth_inv hwf (Expr.WScoped.to_wscopedB (hD.mono (by omega)).1)
      (Expr.WScoped.to_wscopedB hD.1)]
    exact ht
  refine ⟨?_, ?_⟩
  · intro n fvs o hop k hk _ hP N ys r1 C us as hop2 i hi
    obtain ⟨t, ht, -⟩ := hat hop k hk hP
    exact infer_openPis_dom N hop2 ht i hi
  · intro n fvs o hop k hk _ hP N ys r1 C us ds bs hop2
    obtain ⟨t, ht, -⟩ := hat hop k hk hP
    have hR : ∃ tR, inferTypeCore .verified false env (P + N)
        (.app r1 (Expr.mkAppN (Expr.mkAppN (.const C us) ds) bs)) = .ok tR := by
      cases N with
      | zero =>
        simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop2
        obtain ⟨-, hr⟩ := hop2
        exact ⟨t, by rw [← hr]; simpa using ht⟩
      | succ j =>
        obtain ⟨bt, -, hbt, -⟩ := inferTypeCore_openPis_body j hop2 ht
        exact ⟨bt, hbt⟩
    obtain ⟨tR, hR⟩ := hR
    obtain ⟨-, -, -, -, -, -, ta, hta, -⟩ := inferTypeCore_app_inv' hR
    obtain ⟨thd, hthd⟩ := inferTypeCore_mkAppN_fn_inv bs hta
    obtain ⟨tc, htc⟩ := inferTypeCore_mkAppN_fn_inv ds hthd
    obtain ⟨ci, hci, hcil, rfl⟩ := Rules.inferTypeCore_const_inv_full htc
    exact ⟨ci, hci, hcil, fun hsp => spineRow_of_infer ds hthd htc
      (Expr.stripPis_instantiateLevelParams_isSome _ _ _ hsp)⟩

end ConLeche
