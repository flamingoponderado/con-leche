module

public import ConLeche.Verify.Inductives.BlockInv
public import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.BridgeWfImp
import ConLeche.Verify.Extend.Inversions

public section

/-!
# The formers' stage inverted over an arbitrary operations record (fork pilot, `ops-sound`)

The inversion lemmas the formers' stage of the uniform block install reads, restated for any
`ops : CheckerOps CheckM` in place of `pureOps mode`.  Every proof is the text of the lemma of
the same name in `ConLeche` (`Verify/Extend/Inversions`, `Verify/BridgeWfImp`,
`Verify/Inductives/{BlockInv, BlockWF, DirectInv}`, `Semantics/Inductives/BlockConsFind`) with
`pureOps mode` replaced by `ops` and a concrete function by the record's field: the checker's
text is written over `ops`, and its inversion never looks inside an operation.  The run records
(`MemberAt`, `FieldSorts`, `BlockIdxSortsRun`) take `ops` likewise; the originals are these at
`pureOps` (`MemberAt.toOps`, `BlockIdxSortsRun.toOps`).

In a fork proper these would replace the originals in place; they are a separate file here so
that the pilot rebuilds nothing below `Model/Inductives/BlockFormers`.
-/

set_option linter.unusedSimpArgs false

namespace ConLeche.Ops

open Expr

variable {ops : CheckerOps CheckM}

local syntax "close_throw" : tactic
local macro_rules
  | `(tactic| close_throw) =>
    `(tactic| first
        | (exfalso; exact structThrow_ne_ok (by assumption))
        | (exfalso; exact structThrow_ne_ok
            (by simpa [bind, Except.bind] using ‹_›)))

/-- Inversion for `checkConstantVal`. -/
theorem checkConstantVal_inv {env : Env} {cv : ConstantVal} {a b c : Bool}
    (h : checkConstantVal ops env cv a b c = .ok ()) :
    env.find? cv.name = none ∧
    Name.nodup cv.levelParams = true ∧
    cv.type.looseBVarsBounded 0 = true ∧
    cv.type.hasFvar = false ∧
    ∃ stype u,
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve env = true ∧
      ops.inferType env 0 cv.type = .ok stype ∧
      ops.ensureSort env 0 stype = .ok u := by
  simp only [checkConstantVal, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  by_cases hfind : (env.find? cv.name).isSome = true
  case pos => simp [hfind] at h
  simp only [hfind] at h
  by_cases hop : (natOpName cv.name && !a) = true
  case pos =>
    rw [ite_eq_left hop] at h
    exact nomatch h
  simp only [hop] at h
  by_cases hred : (reduceOpNames.contains cv.name && !b) = true
  case pos =>
    rw [ite_eq_left hred] at h
    exact nomatch h
  simp only [hred] at h
  by_cases hsy : (sorryAxNameAt cv.name && !c) = true
  case pos =>
    rw [ite_eq_left hsy] at h
    exact nomatch h
  simp only [hsy] at h
  by_cases hshape : litShapeOk (.axiomInfo cv) = true
  case neg => simp [hshape] at h
  simp only [hshape] at h
  by_cases hnd : Name.nodup cv.levelParams = true
  case neg => simp [hnd] at h
  simp only [hnd] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb] at h
  by_cases hif : cv.type.hasFvar = true
  case pos => simp [hif] at h
  simp only [hif] at h
  by_cases htp : cv.type.allLevelParamsDefined cv.levelParams = true
  case neg => simp [htp] at h
  simp only [htp] at h
  by_cases htr : cv.type.constsResolve env = true
  case neg => simp [htr] at h
  simp only [htr] at h
  cases hst : ops.inferType env 0 cv.type with
  | error e => rw [hst] at h; exact nomatch h
  | ok stype =>
  rw [hst] at h
  try dsimp only at h
  cases hsort : ops.ensureSort env 0 stype with
  | error e => rw [hsort] at h; exact nomatch h
  | ok u =>
  rw [hsort] at h
  have hfind0 : env.find? cv.name = none := by
    revert hfind
    cases env.find? cv.name <;> simp
  exact ⟨hfind0, hnd, hlb,
    by simpa using hif,
    stype, u, htp, htr, by first | rfl | exact hst, by first | rfl | exact hsort⟩

/-- A constant's check says its shape at a literal's name. -/
theorem checkConstantVal_shape {env : Env} {cv : ConstantVal} {a b c : Bool}
    (h : checkConstantVal ops env cv a b c = .ok ()) :
    litShapeOk (.axiomInfo cv) = true := by
  by_cases hs : litShapeOk (.axiomInfo cv) = true
  · exact hs
  exfalso
  simp only [checkConstantVal, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  by_cases hfind : (env.find? cv.name).isSome = true
  · simp [hfind] at h
  simp only [hfind] at h
  by_cases hop : (natOpName cv.name && !a) = true
  · rw [ite_eq_left hop] at h
    exact nomatch h
  simp only [hop] at h
  by_cases hred : (reduceOpNames.contains cv.name && !b) = true
  · rw [ite_eq_left hred] at h
    exact nomatch h
  simp only [hred] at h
  by_cases hsy : (sorryAxNameAt cv.name && !c) = true
  · rw [ite_eq_left hsy] at h
    exact nomatch h
  simp only [hsy] at h
  simp [hs] at h

theorem checkConstantVal_litShapeAt {env : Env} {cv : ConstantVal} {a b c : Bool}
    (h : checkConstantVal ops env cv a b c = .ok ()) : LitShapeAt cv :=
  litShapeAt_of_check (checkConstantVal_shape h)

/-- Only a definition takes a certified operation's name. -/
theorem checkConstantVal_opName {env : Env} {cv : ConstantVal} {a b c : Bool}
    (h : checkConstantVal ops env cv a b c = .ok ())
    (hn : natOpName cv.name = true) : a = true := by
  cases a with
  | true => rfl
  | false =>
  have hop : (natOpName cv.name && !false) = true := by simp [hn]
  simp only [checkConstantVal, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  by_cases hfind : (env.find? cv.name).isSome = true
  · simp [hfind] at h
  simp only [hfind] at h
  rw [ite_eq_left hop] at h
  exact nomatch h

/-- Only a definition takes a certified operation's name, at `allowOp`'s default. -/
theorem checkConstantVal_opName_false {env : Env} {cv : ConstantVal} {b c : Bool}
    (h : checkConstantVal ops env cv false b c = .ok ()) :
    natOpName cv.name = false := by
  cases hn : natOpName cv.name with
  | false => rfl
  | true => exact nomatch checkConstantVal_opName h hn

/-- The type-slot `ConstWF` facts of a successfully checked constant:
level parameters, constant resolution, closedness and fvar-freedom are
all checked outright (the stored type is the declared one). -/
theorem checkConstantVal_typeWF {env : Env} {cv : ConstantVal}
    (h : checkConstantVal ops env cv = .ok ()) :
    cv.type.hasFvar = false ∧
    cv.type.allLevelParamsDefined cv.levelParams = true ∧
    cv.type.constsResolve env = true ∧
    cv.type.looseBVarsBounded 0 = true := by
  obtain ⟨-, -, hlb, hif, -, -, htp, htr, -, -⟩ := checkConstantVal_inv h
  exact ⟨hif, htp, htr, hlb⟩


/-- One member's former, inverted, without the environment cons — at
k members nothing is consed before every former has been checked
(official's `declare_inductive_types`). -/
theorem checkBlockTele_shape {env : Env} {nP : Nat} {ms : MemberShape}
    {cvTa : ConstantVal} {s : Level}
    (h : checkBlockTele ops env nP ms = .ok (cvTa, s)) :
    ∃ cvT : ConstantVal,
      cvT.name = ms.cvT.name ∧ cvT.levelParams = ms.cvT.levelParams ∧
      cvTa = cvT ∧ checkConstantVal ops env cvT = .ok () ∧
      ∃ bs, cvTa.type.stripPis (nP + ms.nIdx) = some (bs, .sort s) := by
  unfold checkBlockTele at h
  obtain ⟨u₀, hccv₀, h⟩ := exceptBind_ok h
  cases u₀
  try simp only at h
  obtain ⟨q, htele, h⟩ := exceptBind_ok h
  obtain ⟨cvTa', s'⟩ := q
  try simp only at h
  obtain ⟨r, hr, h⟩ := exceptBind_ok h
  obtain ⟨bs, tbody⟩ := r
  have hr' := unwrapOr_ok hr
  try simp only at h
  by_cases hc : (tbody == Expr.sort s') = true
  · rw [ite_eq_left hc] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hstrip : cvTa'.type.stripPis (nP + ms.nIdx) = some (bs, Expr.sort s') := by
      rw [hr', beq_iff_eq.mp hc]
    obtain ⟨rfl, -⟩ := checkSumTele_shape htele
    exact ⟨ms.cvT, rfl, rfl, rfl, hccv₀, bs, hstrip⟩
  · rw [ite_eq_right hc] at h
    close_throw

/-- The members' formers, positionally. -/
theorem checkBlockTeles_inv {env : Env} {nP : Nat} :
    ∀ {mss : List MemberShape} {cvs : List (ConstantVal × Level)},
      checkBlockTeles ops env nP mss = .ok cvs →
      cvs.length = mss.length ∧
      ∀ (i : Nat) (ms : MemberShape), mss[i]? = some ms →
        ∃ q, cvs[i]? = some q ∧ checkBlockTele ops env nP ms = .ok q
  | [], cvs, h => by
    simp only [checkBlockTeles, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i ms hms => by simp at hms⟩
  | ms :: rest, cvs, h => by
    unfold checkBlockTeles at h
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨qs, hqs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := checkBlockTeles_inv hqs
    refine ⟨by simp [hlen], ?_⟩
    intro i ms' hms'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hms'
      subst hms'
      exact ⟨q, rfl, hq⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hms' ⊢
      exact hall i ms' hms'

/-- The parameter-domain agreement, positionally: every one of the
`nP` domains is definitionally member 0's. -/
theorem checkBlockDomsAt_inv {env : Env} {off : Nat} {fvs doms : List Expr} :
    ∀ {j : Nat}, checkBlockDomsAt ops env off fvs doms j = .ok () →
      ∀ i, i < j → ∃ a b, fvs[i]? = some a ∧ doms[i]? = some b ∧
        ops.isDefEq env (off + i) (Expr.fvarTypeD a) b = .ok true
  | 0, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, h => by
    unfold checkBlockDomsAt at h
    obtain ⟨a, ha, h⟩ := exceptBind_ok h
    have ha' := unwrapOr_ok ha
    try simp only at h
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    have hb' := unwrapOr_ok hb
    try simp only at h
    obtain ⟨bb, hbb, h⟩ := exceptBind_ok h
    cases bb with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      close_throw
    | true =>
    rw [ite_eq_left rfl] at h
    try simp only at h
    intro i hi
    rcases Nat.lt_or_ge i j with hij | hij
    · exact checkBlockDomsAt_inv h i hij
    · obtain rfl : i = j := by omega
      exact ⟨a, b, ha', hb', hbb⟩

/-- **Official's two agreements between the members**, inverted: every
member from 1 on opens to as many parameter binders as member 0, each
definitionally member 0's, and carries a result sort `Level.isEquiv` to
member 0's. -/
theorem checkBlockAgree_inv {env : Env} {nP : Nat} {cvTa0 : ConstantVal} {s0 : Level} :
    ∀ {cvs : List (ConstantVal × Level)},
      checkBlockAgree ops env nP cvTa0 s0 cvs = .ok () →
      ∀ q ∈ cvs, (Level.isEquiv q.2 s0) = true ∧
        ∃ tfvs0 trest0 tfvs trest,
          openPisAtFvars nP cvTa0.type 0 = some (tfvs0, trest0) ∧
          openPisAtFvars nP q.1.type 0 = some (tfvs, trest) ∧
          tfvs.length = tfvs0.length ∧
          checkBlockDomsAt ops env 0 tfvs
            (tfvs0.map Expr.fvarTypeD) nP = .ok ()
  | [], _ => fun q hq => by simp at hq
  | (cvTa, s) :: rest, h => by
    unfold checkBlockAgree at h
    obtain ⟨q0, hq0, h⟩ := exceptBind_ok h
    have hq0' := unwrapOr_ok hq0
    obtain ⟨tfvs0, trest0⟩ := q0
    try simp only at h
    obtain ⟨q1, hq1, h⟩ := exceptBind_ok h
    have hq1' := unwrapOr_ok hq1
    obtain ⟨tfvs, trest⟩ := q1
    try simp only at h
    by_cases hl : (tfvs.length == tfvs0.length) = true
    case neg => rw [ite_eq_right hl] at h; close_throw
    rw [ite_eq_left hl] at h
    try simp only at h
    obtain ⟨u, hdoms, h⟩ := exceptBind_ok h
    try simp only at h
    cases hs : Level.isEquiv s s0 with
    | false => simp only [hs] at h; close_throw
    | true =>
    simp only [hs, ite_true] at h
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨hs, tfvs0, trest0, tfvs, trest, hq0', hq1', beq_iff_eq.mp hl,
        by cases u; exact hdoms⟩
    · exact checkBlockAgree_inv h q hq

/-- **Stage 1's shape**: member 0's former, the rest of the members'
formers, official's two agreements against member 0, the record
completed with member 0's result sort, and the k formers consed at
once — the environment every constructor is then checked at. -/
theorem checkBlockInds_shape {env envI : Env} {p : BlockShape} {isRec : Bool}
    {p₁ : BlockShape}
    (h : checkBlockInds ops env p isRec = .ok (envI, p₁)) :
    ∃ (ms0 : MemberShape) (rest : List MemberShape) (cvTa0 : ConstantVal) (s0 : Level)
      (cvs : List (ConstantVal × Level)),
      p.members = ms0 :: rest ∧
      p₁ = p.withSort s0 ∧
      envI = consBlockInds p₁ isRec (p.members.map (·.declared)) 0 env ∧
      checkBlockTele ops env p.nP ms0 = .ok (cvTa0, s0) ∧
      checkBlockTeles ops env p.nP rest = .ok cvs ∧
      checkBlockAgree ops env p.nP cvTa0 s0 cvs = .ok () := by
  unfold checkBlockInds at h
  cases hm : p.members with
  | nil => rw [hm] at h; close_throw
  | cons ms0 rest =>
  rw [hm] at h
  try simp only at h
  obtain ⟨q, hq, h⟩ := exceptBind_ok h
  obtain ⟨cvTa0, s0⟩ := q
  try simp only at h
  obtain ⟨cvs, hcvs, h⟩ := exceptBind_ok h
  try simp only at h
  obtain ⟨u, hagree, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ms0, rest, cvTa0, s0, cvs, rfl, rfl, rfl, hq, hcvs, by cases u; exact hagree⟩

/-- **A member under check, against what the stream declares**: its former at its telescope is
the declared one where that shows a telescope, else the declared one's reduct, the declared type
checked and the two compared. -/
structure MemberAt (ops : CheckerOps CheckM) (env : Env) (nP : Nat) (m : MemberShape) : Prop where
  name : m.cvT.name = m.declared.name
  lps : m.cvT.levelParams = m.declared.levelParams
  how : (formerDefHeaded m.declared = false ∧ m.cvT = m.declared) ∨
    (formerDefHeaded m.declared = true ∧ declinedAtDefinition.contains m.declared.name = false ∧
      checkConstantVal ops env m.declared = .ok () ∧
      ops.isDefEq env 0 m.declared.type m.cvT.type = .ok true ∧
      reducedFormer ops env m.declared (nP + m.nIdx) = .ok m.cvT)

/-- The checked teles are the members' formers. -/
theorem checkBlockInds_teles {env : Env} {p : BlockShape}
    {ms0 : MemberShape} {rest : List MemberShape} {cvTa0 : ConstantVal} {s0 : Level}
    {cvs : List (ConstantVal × Level)} (hm : p.members = ms0 :: rest)
    (hq : checkBlockTele ops env p.nP ms0 = .ok (cvTa0, s0))
    (hcvs : checkBlockTeles ops env p.nP rest = .ok cvs) :
    cvTa0 :: cvs.map (·.1) = p.formers := by
  have hone : ∀ {ms : MemberShape} {x : ConstantVal × Level},
      checkBlockTele ops env p.nP ms = .ok x → x.1 = ms.cvT := by
    intro ms x hx
    obtain ⟨cv, s⟩ := x
    unfold checkBlockTele at hx
    obtain ⟨_, -, hx⟩ := exceptBind_ok hx
    obtain ⟨q, htele, hx⟩ := exceptBind_ok hx
    obtain ⟨cvTa', s'⟩ := q
    obtain ⟨r, -, hx⟩ := exceptBind_ok hx
    obtain ⟨rfl, -⟩ := checkSumTele_shape htele
    obtain ⟨bs, tbody⟩ := r
    try simp only at hx
    by_cases hc : (tbody == Expr.sort s') = true
    · rw [ite_eq_left hc] at hx
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
      exact hx.1.symm
    · rw [ite_eq_right hc] at hx
      close_throw
  have hall : ∀ {l : List MemberShape} {xs : List (ConstantVal × Level)},
      checkBlockTeles ops env p.nP l = .ok xs → xs.map (·.1) = l.map (·.cvT) := by
    intro l
    induction l with
    | nil => intro xs hx; simp only [checkBlockTeles, pure, Except.pure, Except.ok.injEq] at hx; subst hx; rfl
    | cons ms l ih =>
      intro xs hx
      unfold checkBlockTeles at hx
      obtain ⟨y, hy, hx⟩ := exceptBind_ok hx
      obtain ⟨ys, hys, hx⟩ := exceptBind_ok hx
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      simp [hone hy, ih hys]
  show _ = p.members.map _
  rw [hm]
  have h0 : cvTa0 = ms0.cvT := hone hq
  simp [h0, hall hcvs]


/-- A member under check meets `MemberDeclaredWF`. -/
theorem MemberAt.declaredWF {env : Env} {nP : Nat} {m : MemberShape}
    (h : MemberAt ops env nP m) : MemberDeclaredWF env m := by
  rcases h.how with ⟨-, he⟩ | ⟨-, -, hc, -⟩
  · exact .inl he.symm
  · obtain ⟨g1, g2, g3, g4⟩ := checkConstantVal_typeWF hc
    exact .inr ⟨g1, g2, g3, g4, checkConstantVal_litShapeAt hc⟩

/-- **What the formers' stage checked of each declared former**: closed, its level parameters
declared, resolving at the block's environment, bounded, at a literal's shape; and every former
the check read is closed. -/
theorem checkBlockInds_declaredFacts {env envI : Env}
    {p : BlockShape} {isRec : Bool} {p₁ : BlockShape}
    (hdecl : ∀ ms ∈ p.members, MemberDeclaredWF env ms)
    (h : checkBlockInds ops env p isRec = .ok (envI, p₁)) :
    (∀ cv ∈ p.members.map (·.declared), cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve env = true ∧
      cv.type.looseBVarsBounded 0 = true ∧ LitShapeAt cv) ∧
    ∀ cvTa ∈ p.formers, cvTa.type.hasFvar = false := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, rfl, rfl, hq, hcvs, -⟩ :=
    checkBlockInds_shape h
  have key : ∀ cvTa ∈ p.formers,
      cvTa.type.hasFvar = false ∧
      cvTa.type.allLevelParamsDefined cvTa.levelParams = true ∧
      cvTa.type.constsResolve env = true ∧
      cvTa.type.looseBVarsBounded 0 = true ∧ LitShapeAt cvTa := by
    intro cvTa hcv
    rw [← checkBlockInds_teles hm hq hcvs] at hcv
    have step : ∀ (ms : MemberShape) (s : Level),
        checkBlockTele ops env p.nP ms = .ok (cvTa, s) →
        cvTa.type.hasFvar = false ∧
        cvTa.type.allLevelParamsDefined cvTa.levelParams = true ∧
        cvTa.type.constsResolve env = true ∧
        cvTa.type.looseBVarsBounded 0 = true ∧ LitShapeAt cvTa := by
      intro ms s hte
      obtain ⟨cvT, -, -, heq, hccv, bs, hstrip⟩ := checkBlockTele_shape hte
      obtain ⟨g1, g2, g3, g4⟩ := checkConstantVal_typeWF hccv
      have g5 := checkConstantVal_litShapeAt hccv
      rw [← heq] at g1 g2 g3 g4 g5
      exact ⟨g1, g2, g3, g4, g5⟩
    simp only [List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact step ms0 s0 hq
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hcv
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hq'
      obtain ⟨hlen, hall⟩ := checkBlockTeles_inv hcvs
      have hil : i < rest.length := by
        rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨q', hq'', hte⟩ := hall i rest[i] (List.getElem?_eq_getElem hil)
      obtain rfl := Option.some.inj (hi.symm.trans hq'')
      exact step rest[i] q.2 hte
  refine ⟨fun cv hcv => ?_, fun cvTa hcv => (key cvTa hcv).1⟩
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
  rcases hdecl ms hms with he | hw
  · rw [he]
    exact key _ (List.mem_map_of_mem hms)
  · exact hw

/-- The formers' stage records each declared former's sort as its block reads it. -/
theorem blockInds_neverZero {env envI : Env} {p : BlockShape} {isRec : Bool} {p₁ : BlockShape} (h : checkBlockInds ops env p isRec = .ok (envI, p₁))
    {j : Nat} {cvS : ConstantVal} (hj : (p.members.map (·.declared))[j]? = some cvS) :
    (blockCapsAt p₁ j isRec).neverZero = true → (formerZ cvS).isNever = true := by
  obtain ⟨-, -, -, s0, -, -, hp₁, -, -, -, -⟩ := checkBlockInds_shape h
  subst hp₁
  rw [blockCapsAt_neverZero]
  have : (p.members.getD j default).declared = cvS := by
    rw [List.getElem?_map] at hj
    cases hm : p.members[j]? with
    | none => rw [hm] at hj; exact nomatch hj
    | some ms =>
      rw [hm] at hj
      cases hj
      rw [List.getD_eq_getElem?_getD, hm]; rfl
  rw [show (BlockShape.withSort p _).members = p.members from rfl, this]
  exact id

/-- **One former's cons, at the formers' stage**: a declared former the stage checked keeps any
well-formed environment its type resolves at well formed (the stage's step). -/
theorem checkBlockInds_cons_envWF {env envI : Env}
    {p : BlockShape} {isRec : Bool} {p₁ : BlockShape}
    (hdecl : ∀ ms ∈ p.members, MemberDeclaredWF env ms)
    (h : checkBlockInds ops env p isRec = .ok (envI, p₁))
    {j : Nat} {cvS : ConstantVal} (hj : (p.members.map (·.declared))[j]? = some cvS)
    {env' : Env} (henv : EnvWF env') (hres : cvS.type.constsResolve env' = true) :
    EnvWF ⟨.indInfo cvS (blockCapsAt p₁ j isRec) :: env'.consts, env'.tables⟩ := by
  obtain ⟨h1, h2, -, h4, h5⟩ :=
    (checkBlockInds_declaredFacts hdecl h).1 cvS (List.mem_of_getElem? hj)
  exact envWF_cons_blockInd henv h1 h2 hres h4 h5 (blockInds_neverZero h hj)


/-- **The k formers are consed at names fresh before the block.** -/
theorem checkBlockInds_fresh {env envI : Env} {p : BlockShape} {isRec : Bool}
    {p₁ : BlockShape}
    (h : checkBlockInds ops env p isRec = .ok (envI, p₁)) :
    ∀ cv ∈ p.formers, env.find? cv.name = none := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, -, -, h0, hcvs, -⟩ := checkBlockInds_shape h
  have hone : ∀ {ms : MemberShape} {cv : ConstantVal} {s : Level},
      checkBlockTele ops env p.nP ms = .ok (cv, s) →
      env.find? cv.name = none := by
    intro ms cv s hh
    obtain ⟨cvT, -, -, heq, hcv, -⟩ := checkBlockTele_shape hh
    obtain ⟨hf, -, -, -, -, -, -, -, -, -⟩ := checkConstantVal_inv hcv
    rw [heq]; exact hf
  intro cv hcv
  rw [← checkBlockInds_teles hm h0 hcvs] at hcv
  rcases List.mem_cons.mp hcv with rfl | hcv'
  · exact hone h0
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcv'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    obtain ⟨hlen, hall⟩ := checkBlockTeles_inv hcvs
    have hil : i < rest.length := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨q', hq', hrun⟩ := hall i (rest[i]) (List.getElem?_eq_getElem hil)
    obtain rfl := Option.some.inj (hi.symm.trans hq')
    exact hone hrun


/-! ## Stage 2: one constructor -/

/-- **The fields' sorts at an accepting walk**: one per field, in field order, each the `ensureSort` of
the field domain's inferred type at the field's own frame, under
the official universe bound (`isProp = false`) or — at a large
eliminator on a `Prop` family — the subsingleton-elimination criterion:
the field is a proposition OR one of the residual's index expressions. -/
abbrev FieldSorts (ops : CheckerOps CheckM) (env : Env) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List Expr) (j : Nat) (sorts : List Level) : Prop :=
  sorts.length = j ∧
  ∀ i, i < j → ∃ fv ty u, fvs[i]? = some fv ∧ sorts[i]? = some u ∧
    ops.inferType env (nP + i) (Expr.fvarTypeD fv) = .ok ty ∧
    ops.ensureSort env (nP + i) ty = .ok u ∧
    (isProp = false → Level.leq u s = true) ∧
    (isProp = true → large = true →
      (Level.isEquiv u .zero) = true ∨ idxArgs.contains fv = true)


/-- **What an accepting index-sorts stage establishes**, positionally: every member's index binders'
sorts. -/
abbrev BlockIdxSortsRun (ops : CheckerOps CheckM) (env₁ : Env) (q : BlockShape)
    (l : List MemberShape) (isorts : List (List Level)) : Prop :=
  isorts.length = l.length ∧
  ∀ (i : Nat) (ms : MemberShape), l[i]? = some ms →
    ∃ is tfvs trest, isorts[i]? = some is ∧
      openPisAtFvars (q.nP + ms.nIdx) ms.cvT.type 0 = some (tfvs, trest) ∧
      FieldSorts ops env₁ true false q.resSort q.nP (tfvs.drop q.nP) [] ms.nIdx is

/-! ## The originals are the instances at `pureOps` -/

theorem _root_.ConLeche.MemberAt.toOps {env : Env} {nP : Nat} {m : MemberShape}
    (h : ConLeche.MemberAt env nP m) : MemberAt (pureOps .verified) env nP m :=
  ⟨h.name, h.lps, h.how⟩

theorem MemberAt.ofOps {env : Env} {nP : Nat} {m : MemberShape}
    (h : MemberAt (pureOps .verified) env nP m) : ConLeche.MemberAt env nP m :=
  ⟨h.name, h.lps, h.how⟩

theorem _root_.ConLeche.BlockIdxSortsRun.toOps {mode : CheckMode} {env₁ : Env} {q : BlockShape}
    {l : List MemberShape} {isorts : List (List Level)}
    (h : ConLeche.BlockIdxSortsRun mode env₁ q l isorts) :
    BlockIdxSortsRun (pureOps mode) env₁ q l isorts := h

end ConLeche.Ops
