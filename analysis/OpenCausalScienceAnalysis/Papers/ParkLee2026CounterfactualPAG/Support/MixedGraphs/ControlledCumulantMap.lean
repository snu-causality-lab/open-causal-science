import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteMomentLabels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformCenteredBasis
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledRowGuards
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-!
The blockwise cumulant map for consistent row indicators. The centered
response-table basis is indexed by the nonbase tables. The right inverse
uses tables that differ from the base in one parent row.
-/

namespace CtfLean.ControlledCumulantMap

open WorldTerms FiniteExogenous CompleteMomentLabels
open scoped BigOperators

section Local

variable {K R A : Type*} [Field K] [Fintype (R → A)]

abbrev Index (R : Type*) {A : Type*} (reference : A) :=
  UniformCenteredBasis.Index (fun _ : R => reference)

noncomputable def indicator [DecidableEq A] (target actual : A) : K :=
  if actual = target then 1 else 0

/-- Coefficient of a row indicator in the uniform centered basis. -/
noncomputable def rowCoefficient [DecidableEq A] (reference : A) (row : R) (outcome : A)
    (i : Index R reference) : K :=
  indicator outcome (i.val row) - indicator outcome reference

theorem row_indicator_expansion [DecidableEq A] [DecidableEq (R → A)] [CharZero K]
    (reference : A) (row : R) (outcome : A) (table : R → A) :
    (indicator outcome (table row) : K) =
      LocalResponseTables.expectation UniformCenteredBasis.uniform
        (fun r : R → A => indicator outcome (r row)) +
      ∑ i : Index R reference, rowCoefficient reference row outcome i *
        UniformCenteredBasis.primal (fun _ : R => reference) i table := by
  exact UniformCenteredBasis.observable_expansion (fun _ : R => reference)
    (fun r => indicator outcome (r row)) table

private noncomputable def changedTable [DecidableEq R] (reference newValue : A)
    (row : R) : R → A :=
  fun r => if r = row then newValue else reference

omit [Fintype (R → A)] in
private theorem changedTable_ne [DecidableEq R] (reference newValue : A)
    (row : R) (different : newValue ≠ reference) :
    changedTable reference newValue row ≠ fun _ => reference := by
  intro same
  apply different
  simpa [changedTable] using congrFun same row

private noncomputable def bump [DecidableEq R] [DecidableEq A] [DecidableEq (R → A)]
    (reference : A) (row : R) (newValue : A) (i : Index R reference) : K :=
  if h : newValue = reference then 0 else
    if i = ⟨changedTable reference newValue row, changedTable_ne reference newValue row h⟩
    then 1 else 0

private theorem eval_bump [DecidableEq R] [DecidableEq A] [DecidableEq (R → A)]
    (reference : A) (row targetRow : R) (outcome newValue : A) :
    (∑ i : Index R reference,
      rowCoefficient reference row outcome i * bump reference targetRow newValue i) =
      (if row = targetRow then indicator outcome newValue - indicator outcome reference else 0 : K) := by
  classical
  unfold bump
  by_cases h : newValue = reference
  · simp [h]
  · let i₀ : Index R reference :=
      ⟨changedTable reference newValue targetRow, changedTable_ne reference newValue targetRow h⟩
    simp only [dite_eq_right h, show (⟨changedTable reference newValue targetRow,
      changedTable_ne reference newValue targetRow h⟩ : Index R reference) = i₀ from rfl,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases same : row = targetRow <;> simp [rowCoefficient, i₀, changedTable, same]

/-- Two one-row table mutations, with opposite signs. -/
noncomputable def localLift [DecidableEq R] [DecidableEq A] [DecidableEq (R → A)]
    (reference : A) (targetRow : R) (plus minus : A) (i : Index R reference) : K :=
  bump reference targetRow plus i - bump reference targetRow minus i

theorem eval_localLift [DecidableEq R] [DecidableEq A] [DecidableEq (R → A)]
    (reference : A) (row targetRow : R) (outcome plus minus : A) :
    (∑ i : Index R reference,
      rowCoefficient reference row outcome i * localLift reference targetRow plus minus i) =
      (if row = targetRow then indicator outcome plus - indicator outcome minus else 0 : K) := by
  unfold localLift
  simp only [mul_sub, Finset.sum_sub_distrib, eval_bump]
  split
  · ring
  · simp

end Local

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]

abbrev Row (v : V) := (p : V) → graph.parent p v → Value p

abbrev Basis (reference : Valuation Value) (v : V) :=
  Index (Row (graph := graph) (Value := Value) v) (reference v)

abbrev Sink (g : Graph V) (C : Finset V) :=
  ControlledRowGuards.Sink g.parent (fun v => v ∈ C)

abbrev Tail (g : Graph V) (C : Finset V) :=
  ControlledRowGuards.ParentOf g.parent (fun v => v ∈ C)

def rowAt (x : Valuation Value) (v : V) : Row (graph := graph) (Value := Value) v :=
  fun p _ => x p

abbrev Corner (reference : Valuation Value) (C : Finset V) :=
  ((s : Subtype (Sink graph C)) → {a : Value s.val // a ≠ reference s.val}) ×
    ((p : Subtype (Tail graph C)) → Value p.val)

noncomputable instance cornerFintype (reference : Valuation Value) (C : Finset V) :
    Fintype (Corner (graph := graph) reference C) := by
  classical
  unfold Corner
  infer_instance

/-- Extend a contextual corner by arbitrary reference values elsewhere. -/
noncomputable def cornerValuation (reference : Valuation Value) (C : Finset V)
    (corner : Corner (graph := graph) reference C) : Valuation Value := by
  classical
  exact fun v => if s : Sink graph C v then (corner.1 ⟨v, s⟩).val else
    if p : Tail graph C v then corner.2 ⟨v, p⟩ else reference v

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
theorem cornerValuation_sink (reference : Valuation Value) (C : Finset V)
    (corner : Corner (graph := graph) reference C) (s : Subtype (Sink graph C)) :
    cornerValuation reference C corner s.val = (corner.1 s).val := by
  classical
  simp [cornerValuation, s.property]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
theorem cornerValuation_tail (reference : Valuation Value) (C : Finset V)
    (corner : Corner (graph := graph) reference C) (p : Subtype (Tail graph C)) :
    cornerValuation reference C corner p.val = corner.2 p := by
  classical
  have notSink : ¬ Sink graph C p.val := fun s => s.2 p.property
  simp [cornerValuation, notSink, p.property]

/-- The block map is the linear expansion of the consistent row indicators
in the nonconstant, centered basis coordinates of the same block. -/
noncomputable def blockMap (reference : Valuation Value) (C : Finset V)
    (theta : ((v : ↥C) → Basis (graph := graph) reference v.val) → K)
    (x : Valuation Value) : K := by
  classical
  exact ∑ i, theta i * ∏ v : ↥C, rowCoefficient (reference v.val)
    (rowAt (graph := graph) x v.val) (x v.val) (i v)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem rows_eq_iff_tail_eq (reference : Valuation Value) (C : Finset V)
    (actual target : Corner (graph := graph) reference C) :
    (∀ v : ↥C, rowAt (graph := graph) (cornerValuation reference C actual) v.val =
                rowAt (graph := graph) (cornerValuation reference C target) v.val)
      ↔ actual.2 = target.2 := by
  constructor
  · intro same
    funext p
    obtain ⟨v, inBlock, edge⟩ := p.property
    have h := congrFun (congrFun (same ⟨v, inBlock⟩) p.val) edge
    simpa only [rowAt, cornerValuation_tail] using h
  · intro same v
    funext p hp
    let tail : Subtype (Tail graph C) := ⟨p, ⟨v.val, v.property, hp⟩⟩
    change cornerValuation reference C actual tail.val =
      cornerValuation reference C target tail.val
    rw [cornerValuation_tail, cornerValuation_tail, same]

private noncomputable def opposite (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (C : Finset V) (target : Corner (graph := graph) reference C) (v : ↥C) : Value v.val := by
  classical
  exact if Sink graph C v.val then reference v.val else
    Classical.choose (different v.val (cornerValuation reference C target v.val))

private noncomputable def liftCorner (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (C : Finset V) (target : Corner (graph := graph) reference C)
    (i : (v : ↥C) → Basis (graph := graph) reference v.val) : K := by
  classical
  exact ∏ v : ↥C, localLift (reference v.val)
    (rowAt (graph := graph) (cornerValuation reference C target) v.val)
    (cornerValuation reference C target v.val) (opposite reference different C target v) (i v)

private theorem tensor_lift_evaluation (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (C : Finset V) (target actual : Corner (graph := graph) reference C) :
    blockMap reference C (liftCorner reference different C target)
      (cornerValuation reference C actual) =
      @ite K (actual = target) (Classical.propDecidable _) 1 0 := by
  classical
  let xt := cornerValuation reference C target
  let xa := cornerValuation reference C actual
  let outputTerm (v : ↥C) (i : Basis (graph := graph) reference v.val) : K :=
    rowCoefficient (reference v.val) (rowAt (graph := graph) xa v.val) (xa v.val) i *
      localLift (reference v.val) (rowAt (graph := graph) xt v.val)
        (xt v.val) (opposite reference different C target v) i
  let atSite (v : ↥C) : K :=
    if rowAt (graph := graph) xa v.val = rowAt (graph := graph) xt v.val then
      indicator (xa v.val) (xt v.val) -
        indicator (xa v.val) (opposite reference different C target v)
    else 0
  have hmap : blockMap reference C (liftCorner reference different C target) xa =
      ∏ v : ↥C, atSite v := by
    calc
      _ = ∑ i : (v : ↥C) → Basis (graph := graph) reference v.val, ∏ v : ↥C, outputTerm v (i v) := by
        unfold blockMap liftCorner
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro v _
        exact mul_comm _ _
      _ = ∏ v : ↥C, ∑ i, outputTerm v i := (Fintype.prod_sum outputTerm).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro v _
        unfold outputTerm atSite
        exact eval_localLift _ _ _ _ _ _
  change blockMap reference C (liftCorner reference different C target) xa = _
  rw [hmap]
  by_cases sameTail : actual.2 = target.2
  · have allRows := (rows_eq_iff_tail_eq reference C actual target).mpr sameTail
    have hsite (v : ↥C) : atSite v =
        if s : Sink graph C v.val then
          (if (actual.1 ⟨v.val, s⟩).val = (target.1 ⟨v.val, s⟩).val then 1 else 0)
        else 1 := by
      unfold atSite
      rw [ite_eq_left (allRows v)]
      by_cases s : Sink graph C v.val
      · have hxa := cornerValuation_sink reference C actual ⟨v.val, s⟩
        have hxt := cornerValuation_sink reference C target ⟨v.val, s⟩
        change xa v.val = _ at hxa
        change xt v.val = _ at hxt
        rw [dite_eq_left s, hxa, hxt]
        simp [opposite, s, indicator, (actual.1 ⟨v.val, s⟩).property.symm, eq_comm]
      · have hp : Tail graph C v.val := by
          by_contra hn
          exact s ⟨v.property, hn⟩
        have equals : xa v.val = xt v.val := by
          let p : Subtype (Tail graph C) := ⟨v.val, hp⟩
          change cornerValuation reference C actual p.val =
            cornerValuation reference C target p.val
          rw [cornerValuation_tail, cornerValuation_tail, sameTail]
        rw [dite_eq_right s, equals]
        simp [opposite, s, indicator, Classical.choose_spec (different v.val (xt v.val))]
    by_cases same : actual = target
    · subst actual
      simp [hsite]
    · have differs : ∃ s : Subtype (Sink graph C), (actual.1 s).val ≠ (target.1 s).val := by
        by_contra no
        apply same
        refine Prod.ext (funext ?_) sameTail
        intro s
        exact Subtype.ext (not_not.mp (fun unequal => no ⟨s, unequal⟩))
      obtain ⟨s, hs⟩ := differs
      have zz : atSite ⟨s.val, s.property.1⟩ = 0 := by
        simpa only [dite_eq_left s.property, ite_eq_right hs] using hsite ⟨s.val, s.property.1⟩
      simpa only [ite_eq_right same] using
        Finset.prod_eq_zero (Finset.mem_univ (⟨s.val, s.property.1⟩ : ↥C)) zz
  · have differentRow : ∃ v : ↥C, rowAt (graph := graph) xa v.val ≠
        rowAt (graph := graph) xt v.val := by
      by_contra h
      apply sameTail
      exact (rows_eq_iff_tail_eq reference C actual target).mp
        (fun v => not_not.mp (fun hv => h ⟨v, hv⟩))
    obtain ⟨v, hv⟩ := differentRow
    have zz : atSite v = 0 := ite_eq_right hv
    have notSame : actual ≠ target := fun h => sameTail (congrArg Prod.snd h)
    simpa only [ite_eq_right notSame] using Finset.prod_eq_zero (Finset.mem_univ v) zz

/-- A single linear section works for every prescribed corner array of the
block and fixes all its non-sink and external-parent contexts simultaneously. -/
noncomputable def blockLift (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (C : Finset V) (kappa : Corner (graph := graph) reference C → K)
    (i : (v : ↥C) → Basis (graph := graph) reference v.val) : K :=
  ∑ target, kappa target * liftCorner reference different C target i

theorem block_right_inverse (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (C : Finset V) (kappa : Corner (graph := graph) reference C → K)
    (corner : Corner (graph := graph) reference C) :
    blockMap reference C (blockLift reference different C kappa)
      (cornerValuation reference C corner) = kappa corner := by
  classical
  let x := cornerValuation reference C corner
  change blockMap reference C (blockLift reference different C kappa) x = _
  have h : blockMap reference C (blockLift reference different C kappa) x =
      ∑ target, kappa target * blockMap reference C (liftCorner reference different C target) x := by
    unfold blockMap blockLift
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h]
  simp only [x, tensor_lift_evaluation, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- All admissible cumulant blocks can be lifted independently. -/
noncomputable def coordinateMap {admissible : Finset V → Prop}
    (reference : Valuation Value) (theta : Label admissible (Basis (graph := graph) reference) → K)
    (B : Block admissible) (corner : Corner (graph := graph) reference B.val) : K :=
  blockMap reference B.val (fun i => theta ⟨B, i⟩) (cornerValuation reference B.val corner)

noncomputable def coordinateLift {admissible : Finset V → Prop}
    (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (kappa : (B : Block admissible) → Corner (graph := graph) reference B.val → K)
    (label : Label admissible (Basis (graph := graph) reference)) : K :=
  blockLift reference different label.1.val (kappa label.1) label.2

theorem coordinates_surjective {admissible : Finset V → Prop}
    (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    Function.Surjective (coordinateMap (admissible := admissible) (K := K) (graph := graph) reference) := by
  intro kappa
  refine ⟨coordinateLift reference different kappa, ?_⟩
  funext B corner
  exact block_right_inverse reference different B.val (kappa B) corner

#print axioms row_indicator_expansion
#print axioms eval_localLift
#print axioms block_right_inverse
#print axioms coordinates_surjective

end CtfLean.ControlledCumulantMap
