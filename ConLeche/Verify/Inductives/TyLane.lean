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
the answers on pieces of it, at the frames of their own openers.  `TyLane ops env P T` lists
them (`P`: the length of the rule prefix, i.e. of the parameters, motives and minor premises):

* `dom`: every binder domain of `T`, opened, is inferred and its type ensured a sort;
* `minor`: the same for every binder of a prefix domain, opened at depth `P` (the fields and
  the `ih`s of a minor premise);
* `spine`: the parameter spine of the constructor in a minor premise's conclusion is
  checked argument by argument (`SpineRow`) against the constructor's stored type;
* `major`: every argument of the last binder's domain (the major premise's: the class's
  parameters and indices) is inferred;
* `count`: a variable of a type ending in a sort is fully applied at the end of a binder's
  telescope (the motive in an `ih`).

At con-leche's own operations all five follow by inverting the one inference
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
structure TyLane (ops : CheckerOps CheckM) (env : Env) (P : Nat) (T : Expr) : Prop where
  dom : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
    ∀ k, k < n → DomOk ops env k (fvs.getD k default).fvarTypeD
  minor : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
    ∀ k, k < n → k < P → ∀ {N : Nat} {ys : List Expr} {r : Expr},
      openPisAtFvars N (fvs.getD k default).fvarTypeD P = some (ys, r) →
      ∀ i, i < N → DomOk ops env (P + i) (ys.getD i default).fvarTypeD
  spine : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
    ∀ k, k < n → k < P → ∀ {N : Nat} {ys : List Expr} {r1 : Expr} {C : Name} {us : List Level}
      {ds bs : List Expr},
      openPisAtFvars N (fvs.getD k default).fvarTypeD P =
        some (ys, .app r1 (Expr.mkAppN (Expr.mkAppN (.const C us) ds) bs)) →
      ∃ ci, env.find? C = some ci ∧ us.length = ci.toConstantVal.levelParams.length ∧
        ((ci.toConstantVal.type.stripPis ds.length).isSome = true →
          SpineRow ops env (P + N)
            (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) ds)
  major : ∀ {k : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars (k + 1) T 0 = some (fvs, o) →
    (∀ A B, o ≠ .forallE A B) → ∀ (f : Expr) (as : List Expr),
      (fvs.getD k default).fvarTypeD = Expr.mkAppN f as →
      ∀ i, i < as.length → ∃ ta, ops.inferType env k (as.getD i default) = .ok ta
  count : ∀ {n : Nat} {fvs : List Expr} {o : Expr}, openPisAtFvars n T 0 = some (fvs, o) →
    ∀ k, k < n → k < P → ∀ {N : Nat} {ys : List Expr} {r : Expr},
      openPisAtFvars N (fvs.getD k default).fvarTypeD P = some (ys, r) →
      ∀ i, i < N → ∀ d', d' ≤ P + i → Expr.WScoped d' (ys.getD i default).fvarTypeD →
      ∀ {m : Nat} {zs : List Expr} {j : Nat} {A : Expr} {as : List Expr},
        openPisAtFvars m (ys.getD i default).fvarTypeD d' =
          some (zs, Expr.mkAppN (.fvar j A) as) →
        ∀ {q : Nat} {s : Level}, EndsInSort q s A → as.length = q

/-! ## The five, at the pure operations -/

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

/-- **An inferred application spine infers every argument.** -/
theorem infer_mkAppN_arg {env : Env} {d : Nat} :
    ∀ (as : List Expr) {f t : Expr},
      inferTypeCore .verified false env d (Expr.mkAppN f as) = .ok t →
      ∀ i, i < as.length → ∃ ta,
        inferTypeCore .verified false env d (as.getD i default) = .ok ta
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | a :: as, f, t, h, i, hi => by
    cases i with
    | zero =>
      obtain ⟨tfa, hfa⟩ := inferTypeCore_mkAppN_fn_inv as (f := .app f a) h
      obtain ⟨-, -, -, -, -, -, ta, hta, -⟩ := inferTypeCore_app_inv' hfa
      exact ⟨ta, hta⟩
    | succ i => exact infer_mkAppN_arg as (f := .app f a) h i (by simpa using hi)

/-- **The inference of a closed type gives the five pieces**, at con-leche's own operations. -/
theorem tyLane_pure {env : Env} (hwf : EnvWF env) {P : Nat} {T S : Expr}
    (hinf : inferTypeCore .verified false env 0 T = .ok S) (hT : ScB 0 T) :
    TyLane (pureOps .verified) env P T := by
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
  refine ⟨hdom, ?_, ?_, ?_, ?_⟩
  · intro n fvs o hop k hk hP N ys r hop2 i hi
    obtain ⟨t, ht, -⟩ := hat hop k hk hP
    exact infer_openPis_dom N hop2 ht i hi
  · intro n fvs o hop k hk hP N ys r1 C us ds bs hop2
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
  · intro k fvs o hop _ f as he i hi
    obtain ⟨t, -, ht, -⟩ := hdom hop k (Nat.lt_succ_self k)
    rw [he] at ht
    exact infer_mkAppN_arg as ht i hi
  · intro n fvs o hop k hk hP N ys r hop2 i hi d' hd' hWS m zs j A as hop3 q s hends
    obtain ⟨t, ht, hD⟩ := hat hop k hk hP
    obtain ⟨t2, u2, ht2, hu2⟩ := infer_openPis_dom N hop2 ht i hi
    obtain ⟨hl, hs, -⟩ := ScB.openPis hop2 hD
    obtain ⟨ty, hye, hty⟩ := hs i _ (List.getElem?_eq_getElem (by omega))
    have hDi : ScB (P + i) (ys.getD i default).fvarTypeD := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hye]
      simpa [Expr.fvarTypeD] using hty
    have hu2' := ensureSortCore_inv hu2
    have hR : ∃ d'' tR uR, inferTypeCore .verified false env d'' (Expr.mkAppN (.fvar j A) as)
        = .ok tR ∧ whnf .verified false env d'' tR = .ok (.sort uR) := by
      cases m with
      | zero =>
        simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop3
        obtain ⟨-, hr⟩ := hop3
        exact ⟨P + i, t2, u2, by rw [← hr]; exact ht2, hu2'⟩
      | succ m =>
        have h2 : inferTypeCore .verified false env d' (ys.getD i default).fvarTypeD = .ok t2 := by
          rw [inferTypeCore_depth_inv hwf (Expr.WScoped.to_wscopedB hWS)
            (Expr.WScoped.to_wscopedB hDi.1)]
          exact ht2
        obtain ⟨bt, ub, hbt, hub⟩ := inferTypeCore_openPis_body m hop3 h2
        exact ⟨_, bt, ub, hbt, ensureSortCore_inv hub⟩
    obtain ⟨d'', tR, uR, hR, hw⟩ := hR
    obtain ⟨tf, hf⟩ := inferTypeCore_mkAppN_fn_inv as hR
    obtain ⟨-, rfl⟩ := Rules.inferTypeCore_fvar_inv hf
    exact inferTypeCore_mkAppN_endsInSort_len as hf hends hR hw

end ConLeche
