module

public import ConLeche.Verify.Inductives.OpsW
public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.RecStage
public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.ClassGenSyntax
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Leaves
import ConLeche.Verify.Knot
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.Level

public section

/-!
# The recursor stage's record, from the GENERATED stage's run

`recStage_of_gen`: the generated recursor stage's run (`GenRecRun`,
`Verify/Inductives/GenRecRun.lean`) supplies the kind-free stage record
`RecStageG` (`Verify/Inductives/RecStage.lean`) at the stored family
`tgtRs out`: the generic recursor-stage proof (`blockRecStaged_runR`)
reads it.

Per recursor the checked constant is the stored one itself
(`RecTyGen.cv0 := cvG`), identified (`ClassRecTyRun.hcvG`) with the
GENERATED type `{ rc.cvR with type := classGenRecTy g c }`, checked by
`classConstOk`.
What the record asks of it:

* it opens `mI + 1` binders (`classGenRecTy_opens`, syntax; the sort of its conclusion
  `motive_c ı⃗ t` is not asked: see `RecTyGen`);
* the elimination level is `structElimLevel p.elim p.large` at every
  recursor, syntactically, so the pin is `isEquiv` reflexivity and the
  counting half is the run's guard (or, at a small eliminator, the level
  `0` itself);
* the family's rule prefix is SHARED SYNTACTICALLY (`RecPrefixSame`): every
  generated type is a telescope over the same prefix `g.pre` (`SameDoms`);
* every stored rule is the generated rule (`ClassRuleRun`).
-/

namespace ConLeche

set_option linter.unusedSectionVars false
variable {ops : ConLeche.CheckerOps ConLeche.CheckM} [hWO : ConLeche.OpsW ops]

/-! ## The pre-pass's classes have motives -/

/-- **Every recursor's class, as the pre-pass reads it, has a motive**:
`classRead` reads a recursor's class as the motive ordinal of its
conclusion's head (`classOfMotiveVar`), an index into the very list of
motive slots `ClassRead.motiveSlot` indexes.  (A fact about the
pre-pass's OUTPUT shape, not about the stream.) -/
theorem classRead_recCls_motive {nP : Nat} {nPc : Name → Nat} {recs : List RecShape}
    {rd : ClassRead} (h : classRead nP nPc recs = some rd) :
    ∀ c ∈ rd.recCls, ∃ s, ClassRead.motiveSlot ⟨rd.slots, []⟩ c = some s := by
  unfold classRead at h
  obtain ⟨rc0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, body⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨slots, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨recCls, hrc, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  intro c hc
  obtain ⟨rc, -, hf⟩ := option_mapM_mem hrc c hc
  obtain ⟨⟨_, concl⟩, -, hf⟩ := Option.bind_eq_some_iff.mp hf
  simp only at hf
  split at hf
  · rename_i q _ _
    unfold classOfMotiveVar at hf
    split at hf
    · obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      exact ⟨_, List.getElem?_eq_getElem hlt⟩
    · exact nomatch hf
  · exact nomatch hf

end ConLeche

namespace ConLeche.Model
open ConLeche.Verify
open ConLeche (CheckMode Env Expr Name Level ConstantVal openPisAtFvars closeTelescope
  ClassGen ClassGenScoped SameDoms EndsInSort classGenRecTy classBinder)


/-- **The generated type is a telescope over the shared prefix.** -/
theorem classGenRecTy_prefix_plain {g : ClassGen} (hg : ClassGenScoped g) {c : Nat}
    {gty : Expr} (hgty : classGenRecTy g c = some gty) :
    ∃ Y B, gty = closeTelescope (g.pre ++ Y) 0 B := by
  obtain ⟨ifs, maj, -, -, rfl, -, -⟩ := ConLeche.classGenRecTy_spec hg hgty
  exact ⟨ifs.map g.binder ++ [maj],
    (g.motVar c).mkAppN (ifs ++ [Expr.fvar (g.pre.length + ifs.length) maj]),
    by rw [List.append_assoc]⟩

/-- **The generated type opens at its binder count** (syntax only: the generator's telescope).
The record `RecTyGen` asks no more of the conclusion: its sort was carried as runs on the
opened conclusion that no proof read (fork `ops-sound`, second pilot; the former
`genConclSort_core`, `classGenRecTy_conclSort_plain`, `isDefEqCore_self`). -/
theorem classGenRecTy_opens {g : ClassGen} (hg : ClassGenScoped g) {c : Nat} {gty : Expr}
    (hgty : classGenRecTy g c = some gty) :
    ∃ fvs o, openPisAtFvars (g.pre.length + (g.cls.getD c default).nIdx + 1) gty 0
        = some (fvs, o) := by
  obtain ⟨ifs, maj, -, hifl, rfl, hcl, hbb⟩ := ConLeche.classGenRecTy_spec hg hgty
  obtain ⟨fvs, o, hop, -, -⟩ := open_of_erasedEq_closeTelescope
    (g.pre ++ ifs.map g.binder ++ [maj]) 0 _ _ hcl hbb (Expr.ErasedEq.rfl _)
  have hn : (g.pre ++ ifs.map g.binder ++ [maj]).length
      = g.pre.length + (g.cls.getD c default).nIdx + 1 := by
    simp only [List.length_map, List.length_append, List.length_singleton, hifl]
  rw [hn] at hop
  exact ⟨fvs, o, hop⟩

/-! ## The stage record from the run -/

open ConLeche (BlockShape BlockShape RecShape GenRecRun ClassRecTyRun FEnv mkFEnv NestState
  ConstantInfo TargetMajor RecStageG RecStage RecPrefixSame tgtRs
  structElimLevel consBlockRecsBare consBlockRecsBareF classFeR classRecOf
  classRulesOk classRuleOk)

section Stage

variable {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool} {pos : NestState}
  {formers : List ConstantVal} {block : List ConstantInfo}
  {memberCtors : List (List (ConstantVal × Nat))}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The stage-(b) list of a generated run: each generated constant, its
class's index count, the family's elimination level. -/
@[expose] def genCvRus (cvGs : List ConstantVal) (recCls : List Nat) (Ms : List TargetMajor)
    (elim : Level) : List (ConstantVal × Nat × Level) :=
  (cvGs.zip recCls).map fun q => (q.1, (Ms.getD q.2 default).nIdx, elim)

/-- **The run at one recursor**: its class, its generated (stored)
constant and type run, its stored entry and its rules' run. -/
theorem genRecRun_at
    (R : GenRecRun ops (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {i : Nat} {rc : RecShape} (hrc : p.recs[i]? = some rc) :
    ∃ c cvG rhss, R.rd.recCls[i]? = some c ∧ R.cvGs[i]? = some cvG ∧
      Nonempty (ClassRecTyRun ops (mkFEnv envC) R.g p.k rc c cvG) ∧
      out[i]? = some (cvG, R.Ms.getD c default, rhss) ∧
      classRulesOk ops (mkFEnv envC)
        (classFeR p R.Ms R.cvGs R.rd.recCls (mkFEnv envC)) R.g
        (classRecOf R.rd.recCls R.cvGs) cvG
        c (R.ctors.getD c []) = .ok rhss ∧
      (genCvRus R.cvGs R.rd.recCls R.Ms (structElimLevel p.elim p.large))[i]?
        = some (cvG, (R.Ms.getD c default).nIdx, structElimLevel p.elim p.large) := by
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  obtain ⟨-, hallG⟩ := ConLeche.classRecTysOk_run hcvGs
  obtain ⟨-, hallO⟩ := ConLeche.classRecsRulesOk_run hrules
  obtain ⟨c, cvG, hc, hG, T⟩ := hallG i rc hrc
  obtain ⟨rhss, ho, hr⟩ := hallO i cvG c hG hc
  refine ⟨c, cvG, rhss, hc, hG, T, ho, hr, ?_⟩
  have hz : (R.cvGs.zip R.rd.recCls)[i]? = some (cvG, c) :=
    List.getElem?_zip_eq_some.mpr ⟨hG, hc⟩
  simp only [genCvRus, List.getElem?_map, hz, Option.map_some]

/-- The large-elimination guard of the run, read at the plain block. -/
theorem genRecRun_small
    (R : GenRecRun ops (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    (hL : p.large = true) : ConLeche.blockLargeElimAllowed p false = true := by
  have h := R.helim
  have hL' : p.large = true := hL
  rw [hL'] at h
  simp only [Bool.true_and, Bool.not_eq_false'] at h
  exact ConLeche.blockLargeElimAllowed_plain h

/-- **One recursor's generated type, its shape**: the record's rule
prefix is the shared prefix's length, and the stored type (the generated
one, `classConstOk`) is a telescope over the shared prefix. -/
theorem genRecTy_shape
    (R : GenRecRun ops (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    (hg : ClassGenScoped R.g) {c : Nat} {rc : RecShape} {cvG : ConstantVal}
    (T : ClassRecTyRun ops (mkFEnv envC) R.g p.k rc c cvG) :
    rc.rP = R.pre.length ∧ ∃ Y B, cvG.type = closeTelescope (R.pre ++ Y) 0 B := by
  have htype : cvG.type = T.gty := T.type_eq
  have hpl : R.pre.length = p.nP + R.rd.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  refine ⟨by rw [T.hrP, hpl]; rfl, ?_⟩
  obtain ⟨Y, B, hY⟩ := classGenRecTy_prefix_plain hg T.hgty
  exact ⟨Y, B, by rw [htype, hY]; rfl⟩

set_option maxHeartbeats 800000 in
/-- **One recursor's generated type, as stage (b)'s major-free record**:
the checked constant is the stored one itself (`cv0 := cvG`), identified
with the generated type under the record's name and level parameters
(`ClassRecTyRun.hcvG`), checked as generated (`classConstOk`); it opens
`mI + 1` binders, its conclusion is sorted at the family's elimination
level, and it is a telescope over the shared prefix. -/
theorem genRecTy_run
    (R : GenRecRun ops (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    (hg : ClassGenScoped R.g) {i c : Nat} {rc : RecShape}
    {cvG : ConstantVal}
    (hrc : p.recs[i]? = some rc) (_hc : R.rd.recCls[i]? = some c)
    (T : ClassRecTyRun ops (mkFEnv envC) R.g p.k rc c cvG) :
    rc.rP = R.pre.length ∧
    (∃ Y B, cvG.type = closeTelescope (R.pre ++ Y) 0 B) ∧
    Nonempty (RecTyGen ops envC p false i rc cvG (R.Ms.getD c default).nIdx
      (structElimLevel p.elim p.large)) := by
  have hcv := ConLeche.classConstOk_checked T.hcv
  have htype : cvG.type = T.gty := T.type_eq
  have hpl : R.pre.length = p.nP + R.rd.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  obtain ⟨fvs, o, hop⟩ := classGenRecTy_opens hg T.hgty
  obtain ⟨-, hM, hR⟩ := ConLeche.recShape_at (q := p) hrc
  have hrP : rc.rP = R.pre.length := by rw [T.hrP, hpl]; rfl
  have hmI : rc.mI = R.pre.length + (R.Ms.getD c default).nIdx := by rw [T.hmI, hrP]; rfl
  have hfl : fvs.length = rc.mI + 1 := by
    rw [ConLeche.Verify.openPisAtFvars_length _ hop, hmI]; rfl
  refine ⟨hrP, ?_, ⟨{
    fvs := fvs, concl := o, maj := fvs[rc.mI]'(by omega),
    cv0 := cvG, hcv0 := ⟨by rw [T.hcvG], by rw [T.hcvG]⟩, hcv := hcv,
    hroom := (by rw [hR, hrP, hpl]; omega),
    hmI' := (by rw [hM, hR, hmI, hrP]),
    hopen := (by rw [hM, hmI, htype]; exact hop),
    hmaj := (by rw [hM]; exact List.getElem?_eq_getElem _) }⟩⟩
  obtain ⟨Y, B, hY⟩ := classGenRecTy_prefix_plain hg T.hgty
  exact ⟨Y, B, by rw [htype, hY]; rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The recursor stage's record, from the GENERATED stage's run**: the
stored family is `tgtRs out`, each recursor's checked constant the generated type under the
record's name and level parameters, the elimination level
`structElimLevel p.elim p.large` throughout, the rule prefix shared
syntactically, every rule the generated one, stored as generated.

* the verified mode (the whole tier): the conclusion's sort is read off the
  inference of the generated type through its ∀ clauses
  (`inferTypeCore_openPis_body`);
* `hg`: the generator's inputs scoped (`ClassGenScoped`: canonical
  parameters, class parameters over the block's, closed former types,
  constructor telescopes over the parameters, minors after their
  motives, the stored prefix the generator's own) — what the ported
  generator lemmas take throughout (`classGenRecTy_spec`, the prefix's
  motive entry), a fact of the run's earlier binds (`genScoped_of_run`). -/
theorem recStage_of_gen
    (R : GenRecRun ops (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    (hg : ClassGenScoped R.g) :
    RecStageG ops envC p (tgtRs out) := by
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  obtain ⟨hlenG, hallG⟩ := ConLeche.classRecTysOk_run hcvGs
  obtain ⟨hlenO, -⟩ := ConLeche.classRecsRulesOk_run hrules
  have hlenC : p.recs.length ≤ R.rd.recCls.length := by
    rcases Nat.eq_zero_or_pos p.recs.length with h0 | hpos
    · omega
    · obtain ⟨c, -, hc, -⟩ := hallG (p.recs.length - 1) _
        (List.getElem?_eq_getElem (show p.recs.length - 1 < p.recs.length by omega))
      have := (List.getElem?_eq_some_iff.mp hc).1
      omega
  have hlenG' : R.cvGs.length = p.recs.length := hlenG
  have hlenOut : out.length = p.recs.length := by rw [hlenO, hlenG']; omega
  generalize hEl : structElimLevel p.elim p.large = elimL
  have hlenR : (genCvRus R.cvGs R.rd.recCls R.Ms elimL).length = p.recs.length := by
    simp only [genCvRus, List.length_map, List.length_zip, hlenG']; omega
  have hlenT : (tgtRs out).length = p.recs.length := by simp [tgtRs, hlenOut]
  -- the run at a stored index
  have hat : ∀ i, i < p.recs.length → ∃ rc c cvG rhss, p.recs[i]? = some rc ∧
      R.rd.recCls[i]? = some c ∧ R.cvGs[i]? = some cvG ∧
      Nonempty (ClassRecTyRun ops (mkFEnv envC) R.g p.k rc c cvG) ∧
      out[i]? = some (cvG, R.Ms.getD c default, rhss) ∧
      classRulesOk ops (mkFEnv envC)
        (classFeR p R.Ms R.cvGs R.rd.recCls (mkFEnv envC)) R.g
        (classRecOf R.rd.recCls R.cvGs) cvG
        c (R.ctors.getD c []) = .ok rhss ∧
      (genCvRus R.cvGs R.rd.recCls R.Ms elimL)[i]? = some (cvG, (R.Ms.getD c default).nIdx, elimL) ∧
      (tgtRs out)[i]? = some (cvG, rhss, (R.Ms.getD c default).nIdx, (R.Ms.getD c default).ctors) := by
    intro i hi
    obtain ⟨rc, hrc⟩ : ∃ rc, p.recs[i]? = some rc := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨c, cvG, rhss, hc, hG, T, ho, hr, hcu⟩ := genRecRun_at R hrc
    rw [hEl] at hcu
    refine ⟨rc, c, cvG, rhss, hrc, hc, hG, T, ho, hr, hcu, ?_⟩
    simp [tgtRs, List.getElem?_map, ho]
  -- the rule-less recursors' environment
  have hfeR : classFeR p R.Ms R.cvGs R.rd.recCls (mkFEnv envC) =
      mkFEnv (consBlockRecsBare p 0 ((tgtRs out).map fun r => (r.1, r.2.2.1)) envC) := by
    unfold classFeR
    rw [ConLeche.consBlockRecsBareF_mkFEnv]
    congr 2
    apply List.ext_getElem?
    intro i
    by_cases hi : i < p.recs.length
    · obtain ⟨rc, c, cvG, rhss, -, hc, hG, -, -, -, -, ht⟩ := hat i hi
      have hz : (R.cvGs.zip R.rd.recCls)[i]? = some (cvG, c) :=
        List.getElem?_zip_eq_some.mpr ⟨hG, hc⟩
      simp [List.getElem?_map, hz, ht]
    · rw [List.getElem?_eq_none (by simp [List.length_zip]; omega),
        List.getElem?_eq_none (by simp [hlenT]; omega)]
  -- every stage-(b) level is the elimination level
  have hels : ∀ u ∈ (genCvRus R.cvGs R.rd.recCls R.Ms elimL).map (·.2.2), u = elimL := by
    intro u hu
    simp only [genCvRus, List.map_map, List.mem_map, Function.comp_def] at hu
    obtain ⟨_, -, rfl⟩ := hu
    rfl
  -- the prefix, per recursor
  have hpre : ∀ (i : Nat) (cv : ConstantVal),
      ((genCvRus R.cvGs R.rd.recCls R.Ms elimL).map (·.1))[i]? = some cv →
      ∃ rc : RecShape, p.recs[i]? = some rc ∧ rc.rP = R.pre.length ∧
        ∃ Y B, cv.type = closeTelescope (R.pre ++ Y) 0 B := by
    intro i cv hcv
    have hi : i < p.recs.length := by
      have := (List.getElem?_eq_some_iff.mp hcv).1
      simp only [List.length_map] at this; omega
    obtain ⟨rc, c, cvG, rhss, hrc, hc, hG, ⟨T⟩, -, -, hcu, -⟩ := hat i hi
    rw [List.getElem?_map, hcu] at hcv
    obtain rfl : cvG = cv := Option.some.inj hcv
    obtain ⟨hrP, hY, -⟩ := genRecTy_run R hg hrc hc T
    exact ⟨rc, hrc, hrP, hY⟩
  have hself : ∀ (Y : List Expr) (B : Expr),
      SameDoms R.pre.length (closeTelescope (R.pre ++ Y) 0 B)
        (closeTelescope (R.pre ++ Y) 0 B) := by
    intro Y B
    have := ConLeche.SameDoms.closeTelescope_append (R.pre) Y Y 0 B B
    exact this
  refine ⟨{
    cvRus := genCvRus R.cvGs R.rd.recCls R.Ms elimL,
    pins := ConLeche.targetRecPins_inv R.pins,
    fam := ⟨R.hk, ?_, ?_, ?_⟩,
    lenT := hlenR, len := hlenT, stored := ?_, tyGen := ?_,
    rulesLenAt := ?_, ruleOut := ?_,
    binds := fun _ _ _ _ _ hr hrhs hctor => genRuleBinds R hr hctor hrhs }⟩
  · -- the counting half
    cases hL : p.large
    · right
      intro u hu
      rw [hels u hu, ← hEl, hL]
      exact ConLeche.Level.isEquiv_of_beq (beq_self_eq_true _)
    · exact .inl (genRecRun_small R hL)
  · -- the pin
    intro u hu
    rw [hels u hu, ← hEl]
    exact ConLeche.Level.isEquiv_of_beq (beq_self_eq_true _)
  · -- the prefix, shared syntactically
    intro cv0 h0
    obtain ⟨rc0, hrc0, hrP0, Y0, B0, hann0⟩ := hpre 0 cv0 h0
    obtain ⟨-, -, hR0⟩ := ConLeche.recShape_at (q := p) hrc0
    have hs0 : SameDoms R.pre.length cv0.type cv0.type := by rw [hann0]; exact hself Y0 B0
    obtain ⟨fvs0, o0, hop0⟩ := ConLeche.SameDoms.open_isSome _ (d := 0) hs0
    refine ⟨fvs0, o0, by rw [hR0, hrP0]; exact hop0, fun i cv hcv => ?_⟩
    obtain ⟨rc, hrc, hrP, Y, B, hann⟩ := hpre i cv hcv
    obtain ⟨-, -, hR⟩ := ConLeche.recShape_at (q := p) hrc
    have hs : SameDoms R.pre.length cv.type cv.type := by rw [hann]; exact hself Y B
    obtain ⟨fvs, o, hop⟩ := ConLeche.SameDoms.open_isSome _ (d := 0) hs
    have hst : SameDoms R.pre.length (closeTelescope (R.pre ++ Y) 0 B)
        (closeTelescope (R.pre ++ Y0) 0 B0) := by
      have := ConLeche.SameDoms.closeTelescope_append (R.pre) Y Y0 0 B B0
      exact this
    have hfe := ConLeche.SameDoms.open _ (by rw [hann, hann0]; exact hst) hop hop0
    refine ⟨by rw [hR, hR0, hrP, hrP0], fvs, o, by rw [hR0, hrP0]; exact hop, by rw [hfe]⟩
  · -- the stored records are stage (b)'s
    apply List.ext_getElem?
    intro i
    by_cases hi : i < p.recs.length
    · obtain ⟨_rc, _c, _cvG, _rhss, -, -, -, -, -, -, hcu, ht⟩ := hat i hi
      simp [List.getElem?_map, hcu, ht]
    · rw [List.getElem?_eq_none (by simp [hlenT]; omega),
        List.getElem?_eq_none (by simp [hlenR]; omega)]
  · -- stage (b) at every recursor
    intro i hi
    obtain ⟨rc, c, cvG, rhss, hrc, hc, -, ⟨T⟩, -, -, hcu, -⟩ := hat i hi
    obtain ⟨-, -, E⟩ := genRecTy_run R hg hrc hc T
    rw [hEl] at E
    exact ⟨rc, cvG, _, _, hrc, hcu, E⟩
  · -- one stored rule per constructor
    intro i r hr
    have hi : i < p.recs.length := by
      have := (List.getElem?_eq_some_iff.mp hr).1; omega
    obtain ⟨_rc, c, _cvG, rhss, -, -, -, -, -, hrl, -, ht⟩ := hat i hi
    rw [ht] at hr
    obtain rfl := Option.some.inj hr
    obtain ⟨hl, -⟩ := ConLeche.classRulesOk_run hrl
    simp only
    rw [hl]
    obtain ⟨hlC, hallC⟩ := ConLeche.classesCtors_run R.hctors
    by_cases hc : c < R.Ms.length
    · obtain ⟨xs, hxs, hrun⟩ := hallC c _ (List.getElem?_eq_getElem hc)
      rw [List.getD_eq_getElem?_getD, hxs, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      exact (ConLeche.classCtorsOf_run hrun).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · -- every stored rule, stored as generated at the rule-less recursors
    intro c r i rhs hr hrhs
    have hi : c < p.recs.length := by
      have := (List.getElem?_eq_some_iff.mp hr).1; omega
    obtain ⟨rc, cc, cvG, rhss, hrc, hc, -, ⟨T⟩, -, hrl, -, ht⟩ := hat c hi
    rw [ht] at hr
    obtain rfl := Option.some.inj hr
    simp only at hrhs
    obtain ⟨-, -, ⟨E⟩⟩ := genRecTy_run R hg hrc hc T
    obtain ⟨hl, hall⟩ := ConLeche.classRulesOk_run hrl
    have hiX : i < (R.ctors.getD cc []).length := by
      rw [← hl]; exact (List.getElem?_eq_some_iff.mp hrhs).1
    obtain ⟨gen, rhs', hrhs', hgen, ⟨Q⟩⟩ := hall i _ (List.getElem?_eq_getElem hiX)
    obtain rfl : rhs' = rhs := Option.some.inj (hrhs'.symm.trans hrhs)
    have hout := Q.hout
    subst hout
    have hres := Q.hres
    obtain ⟨tyR, htyR⟩ : ∃ t, ops.inferType
        (classFeR p R.Ms R.cvGs R.rd.recCls (mkFEnv envC)).env 0 rhs' = .ok t :=
      ⟨_, Q.htyR⟩
    rw [hfeR] at hres
    simp only [ConLeche.constsResolveF_eq] at hres
    rw [hfeR, ConLeche.mkFEnv_env] at htyR
    exact ⟨rc, hrc, ⟨Q.hbv, Q.hfv, by rw [← E.lps_eq]; exact Q.hlp, hres, ⟨_, htyR⟩⟩⟩

end Stage

end ConLeche.Model
