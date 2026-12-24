import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CartesianPartitions
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DeterministicResponsePolynomials
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RestrictedResponseEventPolynomials

/-! Deterministic response evaluations turn polynomial factor support into
Cartesian decompositions of the actual Boolean event. -/

namespace CtfLean.CartesianResponseFactors

open WorldTerms FiniteExogenous CompleteMomentLabels EvidenceCumulants
open ResponseEventPolynomials DeterministicResponsePolynomials
open RestrictedResponseEventPolynomials
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (reference : Valuation Value) (bidirected : V → V → Prop)

local notation "Coordinate" => Label (Connected bidirected)
  (ControlledCumulantMap.Basis (graph := graph) reference)
local notation "Polynomial" => MvPolynomial Coordinate ℝ

/-- A deterministic evaluation of a polynomial uses only the tables in
blocks indexing variables of the polynomial. -/
theorem deterministic_eval_eq_of_factor_support
    (active : Finset V) (piece : Polynomial)
    (locality : ∀ label ∈ piece.vars, label.1.val ⊆ active)
    (first second : ResponseState Value graph)
    (agree : ∀ v ∈ active, first v = second v) :
    MvPolynomial.eval (deterministicCoordinates reference bidirected first) piece =
      MvPolynomial.eval (deterministicCoordinates reference bidirected second) piece := by
  apply MvPolynomial.eval₂_congr
  intro label exponent positive nonzero
  have listed : label ∈ piece.vars :=
    (MvPolynomial.mem_vars_iff_mem_support label).mpr
      ⟨exponent, MvPolynomial.mem_support_iff.mpr nonzero, positive⟩
  exact deterministicCoordinates_eq_of_block_agreement reference bidirected first second label
    (fun v mem => agree v (locality label listed mem))

/-- A tuple belongs to the event exactly when all factors are nonzero at
its deterministic response coordinates. -/
theorem event_iff_deterministic_factors_ne_zero
    {Index : Type} [Fintype Index] (event : ResponseState Value graph → Prop)
    (pieces : Index → Polynomial)
    (factorization : eventPolynomial reference bidirected event = ∏ i, pieces i)
    (tables : ResponseState Value graph) :
    event tables ↔ ∀ i, MvPolynomial.eval (deterministicCoordinates reference bidirected tables)
      (pieces i) ≠ 0 := by
  classical
  have product := congrArg (MvPolynomial.eval (deterministicCoordinates reference bidirected tables))
    factorization
  rw [eval_eventPolynomial_at_deterministic, map_prod] at product
  have nonzeroProduct :
      (∏ i, MvPolynomial.eval (deterministicCoordinates reference bidirected tables)
        (pieces i)) ≠ 0 ↔
      ∀ i, MvPolynomial.eval (deterministicCoordinates reference bidirected tables)
        (pieces i) ≠ 0 := by
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  rw [← nonzeroProduct, ← product]
  by_cases accepted : event tables <;> simp [accepted]

/-- A factorization with factors confined to specified blocks forces the
full event to equal the intersection of the lifted block projections. -/
theorem event_iff_factor_projections
    {Index : Type} [Fintype Index] (event : ResponseState Value graph → Prop)
    (blocks : Index → Finset V) (pieces : Index → Polynomial)
    (locality : ∀ i, ∀ label ∈ (pieces i).vars, label.1.val ⊆ blocks i)
    (factorization : eventPolynomial reference bidirected event = ∏ i, pieces i)
    (tables : ResponseState Value graph) :
    event tables ↔ ∀ i, ∃ original : ResponseState Value graph,
      event original ∧ ∀ v ∈ blocks i, tables v = original v := by
  constructor
  · intro accepted i
    exact ⟨tables, accepted, fun _ _ => rfl⟩
  · intro projections
    apply (event_iff_deterministic_factors_ne_zero reference bidirected event pieces
      factorization tables).mpr
    intro i
    obtain ⟨original, accepted, agree⟩ := projections i
    rw [deterministic_eval_eq_of_factor_support reference bidirected (blocks i) (pieces i)
      (locality i) tables original agree]
    exact (event_iff_deterministic_factors_ne_zero reference bidirected event pieces
      factorization original).mp accepted i

/-- The binary factorization case gives Cartesian recombination along the
supports of `p` and `q` whenever those supports form disjoint blocks. -/
theorem event_iff_two_factor_projections (event : ResponseState Value graph → Prop)
    (left right : Finset V) (p q : Polynomial)
    (left_local : ∀ label ∈ p.vars, label.1.val ⊆ left)
    (right_local : ∀ label ∈ q.vars, label.1.val ⊆ right)
    (factors : eventPolynomial reference bidirected event = p * q)
    (tables : ResponseState Value graph) :
    event tables ↔
      (∃ original : ResponseState Value graph, event original ∧
        ∀ v ∈ left, tables v = original v) ∧
      (∃ original : ResponseState Value graph, event original ∧
        ∀ v ∈ right, tables v = original v) := by
  let blocks (i : Bool) := if i then left else right
  let pieces (i : Bool) := if i then p else q
  have locality : ∀ i, ∀ label ∈ (pieces i).vars, label.1.val ⊆ blocks i := by
    intro i
    cases i
    · exact right_local
    · exact left_local
  have product : eventPolynomial reference bidirected event = ∏ i, pieces i := by
    rw [Fintype.prod_bool]
    exact factors
  have iffProjections := event_iff_factor_projections reference bidirected event blocks pieces
    locality product tables
  constructor
  · intro accepted
    exact ⟨iffProjections.mp accepted true, iffProjections.mp accepted false⟩
  · rintro ⟨leftWitness, rightWitness⟩
    apply iffProjections.mpr
    intro i
    cases i
    · exact rightWitness
    · exact leftWitness

/-- If factor supports lie in the blocks of a partition of retained
coordinates, that partition is Cartesian for the projected event. -/
theorem cartesian_projection_of_factorization (event : ResponseState Value graph → Prop)
    {active : Finset V} (partition : Finpartition active)
    (pieces : ↥partition.parts → Polynomial)
    (locality : ∀ i, ∀ label ∈ (pieces i).vars, label.1.val ⊆ i.val)
    (factors : eventPolynomial reference bidirected event = ∏ i, pieces i) :
    CartesianPartitions.Cartesian (fun row : ResponseSubtuple Value graph active =>
      ∃ full : ResponseState Value graph, event full ∧ restrictTables active full = row) partition := by
  intro row
  constructor
  · intro original block _
    exact ⟨row, original, fun _ _ => rfl⟩
  · intro projections
    let extend (v : V) : ResponseTable Value graph v :=
      if hv : v ∈ active then row ⟨v, hv⟩ else fun _ => reference v
    have projects : restrictTables active extend = row := by
      funext v
      exact dite_eq_left v.property
    refine ⟨extend, ?_, projects⟩
    apply (event_iff_factor_projections reference bidirected event Subtype.val pieces
      locality factors extend).mpr
    intro i
    obtain ⟨witness, ⟨original, accepted, originalProjects⟩, agrees⟩ := projections i.val i.property
    refine ⟨original, accepted, ?_⟩
    intro v member
    let index : ↥active := ⟨v, partition.subset i.property member⟩
    calc extend v = row index := congrFun projects index
      _ = witness index := agrees index member
      _ = original v := (congrFun originalProjects index).symm

#print axioms deterministic_eval_eq_of_factor_support
#print axioms event_iff_deterministic_factors_ne_zero
#print axioms event_iff_factor_projections
#print axioms event_iff_two_factor_projections
#print axioms cartesian_projection_of_factorization

end CtfLean.CartesianResponseFactors
