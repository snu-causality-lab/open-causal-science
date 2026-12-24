import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalEvidenceBox
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceCumulants

/-! Rational block parameters retain the exact centered-moment
specification of the actual Evidence SCM. -/

namespace CtfLean.EvidenceMixedMoments

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open EvidenceRootModel EvidenceOpenRealization EvidenceRootExpectation
open CompleteMomentLabels CompleteMomentExpansion
open RationalWitnessWeights FiniteProductLaw BlockSelectionExpansion EdgeSignMoments LocalResponseTables
open scoped BigOperators

variable {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex]
variable {Value Basis : Vertex → Type} {graph : Graph Vertex}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, Fintype (Basis v)] [∀ v, DecidableEq (Basis v)]
variable (bidirected : Vertex → Vertex → Prop)

local notation "Admissible" => Connected bidirected
local notation "Key" => Label Admissible Basis
local notation "EdgesForLabels" => packedEndpoints (admissible := Admissible) (Basis := Basis) bidirected
local notation "LabelOfEdge" => packedLabel (admissible := Admissible) (Basis := Basis) bidirected

private theorem finiteMass_singleton {A : Type} [Fintype A] (weight : A → ℝ) (point : A) :
    finiteMass weight (fun other => other = point) = weight point := by
  classical
  unfold finiteMass
  rw [Finset.sum_eq_single point]
  · exact ite_eq_left rfl
  · intro other _ different
    exact ite_eq_right different
  · exact fun absent => (absent (Finset.mem_univ point)).elim

/-- An open neighborhood of partition coordinates is realized by positive
finite SCMs. The displayed equations concern the actual law of each SCM. -/
theorem open_rational_partition_moments
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (defaultBasis : ∀ v, Basis v)
    (reference : ∀ v, ResponseTable Value graph v → ℚ)
    (primal : ∀ v, Basis v → ResponseTable Value graph v → ℝ)
    (dual : ∀ v, Basis v → ResponseTable Value graph v → ℚ)
    (reference_positive : ∀ v r, 0 < reference v r)
    (reference_total : ∀ v, ∑ r, reference v r = 1)
    (primal_centered : ∀ v b, expectation (fun r => (reference v r : ℝ)) (primal v b) = 0)
    (dual_centered : ∀ v b, expectation (reference v) (dual v b) = 0)
    (paired : ∀ v b c, expectation (fun r => (reference v r : ℝ))
      (fun r => primal v b r * (dual v c r : ℝ)) =
      if b = c then 1 else 0) :
    ∃ box : Set (Key → ℚ), IsOpen box ∧ (0 : Key → ℚ) ∈ box ∧
      ∀ target ∈ box, ∃ (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
        (finite : Fintype m.State),
        (∃ roots : CliqueRootRecording.Presentation m, ∀ r a, IsRational (roots.weight r a)) ∧
        RationalRows m.law ∧
        (∀ tables : ResponseState Value graph,
          0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables)) ∧
        letI := finite
        ∀ active requested, centeredMoment bidirected m primal active requested =
          partitionSum bidirected (fun key => (target key : ℝ)) active requested := by
  classical
  let pivot (key : Key) := Classical.choose (label_admissible key).1
  have pivot_in_block (key : Key) : pivot key ∈ vertices key :=
    Classical.choose_spec (label_admissible key).1
  have fwd (e : Fin (Fintype.card (EdgeRoot bidirected Admissible Basis))) :
      bidirected (EdgesForLabels e).1 (EdgesForLabels e).2 :=
    (packed_endpoint_scope bidirected e).2.2.2
  have bwd (e : Fin (Fintype.card (EdgeRoot bidirected Admissible Basis))) :
      bidirected (EdgesForLabels e).2 (EdgesForLabels e).1 := symmetric _ _ (fwd e)
  obtain ⟨box, openBox, containsZero, realizes⟩ := open_box_of_rational_evidence_scms
    EdgesForLabels LabelOfEdge bidirected fwd bwd vertices pivot pivot_in_block reference
      (fun v key => basisAt defaultBasis key v) dual reference_positive reference_total dual_centered
  refine ⟨box, openBox, containsZero, ?_⟩
  intro target in_box
  obtain ⟨coefficient, zeroOutside, products, normalized, positive, roots, rows, fullSupport⟩ :=
    realizes target in_box
  let co (v : Vertex) (key : Key) : ℝ := coefficient v key
  let ref (v : Vertex) (r : ResponseTable Value graph v) : ℝ := reference v r
  let du (v : Vertex) (b : Basis v) (r : ResponseTable Value graph v) : ℝ := dual v b r
  let p := perturbedTables EdgesForLabels LabelOfEdge ref (fun v key => basisAt defaultBasis key v) du co
  have realZero (v : Vertex) (key : Key) (outside : v ∉ vertices key) : co v key = 0 := by
    simp only [co, zeroOutside v key outside, Rat.cast_zero]
  have realProduct (key : Key) : (∏ v ∈ vertices key, co v key) = (target key : ℝ) := by
    change (∏ v ∈ vertices key, (Rat.castHom ℝ) (coefficient v key)) = (Rat.castHom ℝ) (target key)
    rw [← map_prod, products]
  let m := positiveModel EdgesForLabels bidirected fwd bwd p normalized positive
  refine ⟨m, (inferInstance : Fintype (State EdgesForLabels Value graph)), roots, rows, fullSupport, ?_⟩
  intro active requested
  rw [← centered_moment_eq_partition_sum bidirected ref defaultBasis primal du
    primal_centered paired co realZero (fun key => (target key : ℝ)) realProduct active requested normalized]
  unfold centeredMoment
  apply Finset.sum_congr rfl
  intro point _
  congr 1
  change mass (law EdgesForLabels p normalized positive) (fun other => other = point) = _
  rw [law_mass]
  exact finiteMass_singleton (productWeight (rootWeight EdgesForLabels p)) point

#print axioms open_rational_partition_moments

end CtfLean.EvidenceMixedMoments
