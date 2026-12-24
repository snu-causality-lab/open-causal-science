import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ResponseEventPolynomials
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DisconnectedCumulants

/-! A deterministic tuple evaluates the event polynomial to its Boolean
indicator. The substitution uses only singleton cumulants. -/

namespace CtfLean.DeterministicResponsePolynomials

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels CombinatorialCumulants DisconnectedCumulants
open FiniteObservableMoments ResponseEventPolynomials
open scoped BigOperators

private def pointLaw : FiniteLaw Unit ℝ where
  rows := [((), 1)]
  nonnegative := by
    intro row member
    obtain rfl := List.mem_singleton.mp member
    exact zero_le_one
  normalized := by simp only [rowMass, ite_true, add_zero]

private theorem point_mass (event : Unit → Prop) :
    mass pointLaw event = (by classical exact if event () then 1 else 0) := by
  classical
  unfold mass eventMass pointLaw rowMass
  exact add_zero _

section Products

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Basis : V → Type}

private noncomputable def productMoments (observable : ∀ v, Basis v → ℝ) : Family Basis ℝ :=
  fun active requested => ∏ v : ↥active, observable v.val (requested v)

omit [Fintype V] in
private theorem productMoments_split (observable : ∀ v, Basis v → ℝ) (active splitOn : Finset V)
    (requested : (v : ↥active) → Basis v.val) :
    productMoments observable active requested =
      productMoments observable (active ∩ splitOn)
        (restrictIndices requested Finset.inter_subset_left) *
      productMoments observable (active \ splitOn)
        (restrictIndices requested Finset.sdiff_subset) := by
  classical
  let factor (v : V) := if inside : v ∈ active then observable v (requested ⟨v, inside⟩) else 1
  have restrict (block : Finset V) (inside : block ⊆ active) :
      productMoments observable block (restrictIndices requested inside) =
        ∏ v ∈ block, factor v := by
    unfold productMoments
    rw [← Finset.prod_attach block factor]
    apply Finset.prod_congr rfl
    intro v _
    simp only [factor, dite_eq_left (inside v.property), restrictIndices]
  have union : (active ∩ splitOn) ∪ (active \ splitOn) = active := by
    ext v
    by_cases retained : v ∈ splitOn <;> simp
  have disjoint : Disjoint (active ∩ splitOn) (active \ splitOn) :=
    Finset.disjoint_left.mpr fun _ l r => (Finset.mem_sdiff.mp r).2 (Finset.mem_inter.mp l).2
  change productMoments observable active (restrictIndices requested Finset.Subset.rfl) = _
  rw [restrict active Finset.Subset.rfl, restrict _ Finset.inter_subset_left,
    restrict _ Finset.sdiff_subset, ← Finset.prod_union disjoint, union]

private theorem productMoments_cumulants_zero (observable : ∀ v, Basis v → ℝ)
    (active : Finset V) (many : 1 < active.card) (requested : (v : ↥active) → Basis v.val) :
    cumulants (productMoments observable) active requested = 0 := by
  obtain ⟨v, belongs⟩ := Finset.card_pos.mp (by omega : 0 < active.card)
  have left : (active ∩ {v}).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨belongs, Finset.mem_singleton_self _⟩⟩
  have right : (active \ {v}).Nonempty := by
    by_contra no
    have singleton : active = {v} := by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro present
        by_contra other
        exact no ⟨x, Finset.mem_sdiff.mpr ⟨present, fun same => other (Finset.mem_singleton.mp same)⟩⟩
      · rintro rfl
        exact belongs
    rw [singleton, Finset.card_singleton] at many
    exact (Nat.lt_irrefl 1 many).elim
  exact cumulant_zero_of_split_moments (productMoments observable) active {v} requested left right
    (fun smaller _ indices _ _ => productMoments_split observable smaller {v} indices)

private theorem cumulants_singleton_eq_moments (moments : Family Basis ℝ) (active : Finset V)
    (cardinality : active.card = 1) (requested : (v : ↥active) → Basis v.val) :
    cumulants moments active requested = moments active requested := by
  classical
  have nonempty : active.Nonempty := Finset.card_pos.mp (by omega)
  have only (p : Partition active) : p = singlePart active nonempty := by
    have partEq (B : Finset V) (member : B ∈ p.val) : B = active := by
      apply Finset.eq_of_subset_of_card_le (part_subset p ⟨B, member⟩)
      rw [cardinality]
      exact Finset.card_pos.mpr (p.property.1 B member)
    apply Subtype.ext
    change p.val = {active}
    ext B
    rw [Finset.mem_singleton]
    constructor
    · exact partEq B
    · rintro rfl
      obtain ⟨v, belongs⟩ := nonempty
      obtain ⟨part, present, _⟩ := (p.property.2.2 v).mp belongs
      exact partEq part present ▸ present
  have : Unique (Partition active) := ⟨⟨singlePart active nonempty⟩, only⟩
  have expansion := (cumulants_spec moments).2 active requested nonempty
  unfold partitionMoment at expansion
  rw [Fintype.sum_unique, only default, partProduct_single] at expansion
  exact expansion

end Products

section Response

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (reference : Valuation Value) (bidirected : V → V → Prop)

local notation "TableBasis" => ControlledCumulantMap.Basis (graph := graph) reference
local notation "Coordinate" => Label (Connected bidirected) TableBasis

private def deterministicModel (tables : ResponseState Value graph) : Model Value Unit graph :=
  ⟨fun v _ => tables v⟩

private noncomputable def pointMoments (tables : ResponseState Value graph) : Family TableBasis ℝ :=
  atomMoment pointLaw (fun v index state => UniformCenteredBasis.primal (fun _ => reference v)
    index (responseState (deterministicModel tables) state v))

omit [Fintype V] [DecidableEq V] in
private theorem pointMoments_eq_product (tables : ResponseState Value graph) :
    pointMoments reference tables = productMoments (fun v index =>
      UniformCenteredBasis.primal (fun _ => reference v) index (tables v)) := by
  funext active requested
  unfold pointMoments atomMoment productMoments
  rw [Fintype.sum_unique]
  simp only [point_mass, Subsingleton.elim (_ : Unit) default, ite_true, one_mul]
  rfl

noncomputable def deterministicCoordinates (tables : ResponseState Value graph) : Coordinate → ℝ :=
  fun label => cumulants (pointMoments reference tables) label.1.val label.2

theorem deterministicCoordinates_zero_of_many (tables : ResponseState Value graph)
    (label : Coordinate) (many : 1 < label.1.val.card) :
    deterministicCoordinates reference bidirected tables label = 0 := by
  unfold deterministicCoordinates
  rw [pointMoments_eq_product]
  exact productMoments_cumulants_zero _ _ many _

theorem deterministicCoordinates_of_singleton (tables : ResponseState Value graph)
    (label : Coordinate) (one : label.1.val.card = 1) :
    deterministicCoordinates reference bidirected tables label =
      ∏ v : ↥label.1.val, UniformCenteredBasis.primal (fun _ => reference v.val)
        (label.2 v) (tables v.val) := by
  unfold deterministicCoordinates
  rw [cumulants_singleton_eq_moments _ _ one, pointMoments_eq_product]
  rfl

/-- At a deterministic tuple, each coordinate is determined by the local
tables in its block. Nonsingleton coordinates are identically zero. -/
theorem deterministicCoordinates_eq_of_block_agreement
    (first second : ResponseState Value graph) (label : Coordinate)
    (agree : ∀ v ∈ label.1.val, first v = second v) :
    deterministicCoordinates reference bidirected first label =
      deterministicCoordinates reference bidirected second label := by
  by_cases many : 1 < label.1.val.card
  · rw [deterministicCoordinates_zero_of_many _ _ _ _ many,
      deterministicCoordinates_zero_of_many _ _ _ _ many]
  · have positive := Finset.card_pos.mpr label.1.property.1
    have one : label.1.val.card = 1 := by omega
    rw [deterministicCoordinates_of_singleton _ _ _ _ one,
      deterministicCoordinates_of_singleton _ _ _ _ one]
    apply Finset.prod_congr rfl
    intro v _
    rw [agree v.val v.property]

private theorem deterministic_has_connected_cumulants (tables : ResponseState Value graph) :
    HasCumulants (pointMoments reference tables)
      (zeroExtend (deterministicCoordinates reference bidirected tables)) := by
  classical
  have equality : cumulants (pointMoments reference tables) =
      zeroExtend (deterministicCoordinates reference bidirected tables) := by
    funext active requested
    unfold zeroExtend
    split
    next connected => rfl
    next disconnected =>
      by_cases empty : active = ∅
      · subst active
        exact (cumulants_spec (pointMoments reference tables)).1 requested
      · have nonempty := Finset.nonempty_of_ne_empty empty
        have many : 1 < active.card := by
          by_contra notMany
          have singleton : active.card = 1 := by
            have positive := Finset.card_pos.mpr nonempty
            omega
          obtain ⟨v, isSingleton⟩ := Finset.card_eq_one.mp singleton
          apply disconnected
          subst active
          refine ⟨Finset.singleton_nonempty _, ?_⟩
          intro x y hx hy
          obtain rfl := Finset.mem_singleton.mp hx
          obtain rfl := Finset.mem_singleton.mp hy
          exact .stay
        rw [pointMoments_eq_product]
        exact productMoments_cumulants_zero _ active many requested
  rw [← equality]
  exact cumulants_spec _

/-- The point evaluation remains meaningful whether or not the deterministic
response tuple is observationally positive. -/
theorem eval_eventPolynomial_at_deterministic (event : ResponseState Value graph → Prop)
    (tables : ResponseState Value graph) :
    MvPolynomial.eval (deterministicCoordinates reference bidirected tables)
        (eventPolynomial reference bidirected event) =
      (by classical exact if event tables then 1 else 0) := by
  rw [← event_mass_eq_eval_of_connected_moments reference (deterministicModel tables) pointLaw
    (deterministicCoordinates reference bidirected tables)
    (deterministic_has_connected_cumulants reference bidirected tables) event]
  exact point_mass (fun _ => event tables)

theorem eventPolynomial_ne_zero_of_nonempty (event : ResponseState Value graph → Prop)
    (nonempty : ∃ tables, event tables) : eventPolynomial reference bidirected event ≠ 0 := by
  obtain ⟨tables, accepted⟩ := nonempty
  intro zero
  have atPoint := eval_eventPolynomial_at_deterministic reference bidirected event tables
  rw [zero, map_zero, ite_eq_left accepted] at atPoint
  exact zero_ne_one atPoint

/-- Proportional polynomials of nonempty events have the same indicators
at all deterministic tuples, and the scalar equals one. -/
theorem equal_eventPolynomial_of_nonempty_scalar
    (first second : ResponseState Value graph → Prop) (scalar : ℝ)
    (nonempty : ∃ tables, first tables)
    (associate : eventPolynomial reference bidirected first =
      MvPolynomial.C scalar * eventPolynomial reference bidirected second) :
    scalar = 1 ∧ ∀ tables, first tables ↔ second tables := by
  classical
  have indicators (tables : ResponseState Value graph) :
      (if first tables then 1 else 0 : ℝ) = scalar * (if second tables then 1 else 0) := by
    have atPoint := congrArg
      (MvPolynomial.eval (deterministicCoordinates reference bidirected tables)) associate
    simpa only [map_mul, MvPolynomial.eval_C, eval_eventPolynomial_at_deterministic] using atPoint
  obtain ⟨point, accepted⟩ := nonempty
  have secondAccepted : second point := by
    by_contra rejected
    have impossible := indicators point
    rw [ite_eq_left accepted, ite_eq_right rejected, mul_zero] at impossible
    exact one_ne_zero impossible
  have scalarOne := indicators point
  rw [ite_eq_left accepted, ite_eq_left secondAccepted, mul_one] at scalarOne
  refine ⟨scalarOne.symm, ?_⟩
  intro tables
  have atPoint := indicators tables
  rw [← scalarOne, one_mul] at atPoint
  constructor
  · intro h
    by_contra no
    rw [ite_eq_left h, ite_eq_right no] at atPoint
    exact one_ne_zero atPoint
  · intro h
    by_contra no
    rw [ite_eq_right no, ite_eq_left h] at atPoint
    exact zero_ne_one atPoint

end Response

#print axioms deterministicCoordinates_zero_of_many
#print axioms deterministicCoordinates_of_singleton
#print axioms deterministicCoordinates_eq_of_block_agreement
#print axioms eval_eventPolynomial_at_deterministic
#print axioms equal_eventPolynomial_of_nonempty_scalar

end CtfLean.DeterministicResponsePolynomials
