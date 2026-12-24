import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceOpenRealization
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceRootExpectation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteMomentExpansion

/-! Mixed centered moments of the positive finite SCM as partition sums. -/

namespace CtfLean.EvidenceMixedMoments

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open EvidenceRootModel EvidenceOpenRealization EvidenceRootExpectation
open CompleteMomentLabels CompleteMomentExpansion
open FiniteProductLaw BlockSelectionExpansion EdgeSignMoments LocalResponseTables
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

noncomputable def partitionSum (target : Key → ℝ) (active : Finset Vertex)
    (requested : (site : ↥active) → Basis site.val) : ℝ := by
  classical
  exact ∑ partition : {pieces : Finset (Finset Vertex) // AdmissiblePartition Admissible active pieces},
    ∏ piece ∈ partition.val.attach, target (labelForPiece active requested partition.property piece)

/-- The root-law atoms give the same mixed moment as the admissible
partition sum indexed by the block coordinates. -/
theorem centered_moment_eq_partition_sum
    (reference : ∀ v, ResponseTable Value graph v → ℝ)
    (defaultBasis : ∀ v, Basis v)
    (primal dual : ∀ v, Basis v → ResponseTable Value graph v → ℝ)
    (primal_centered : ∀ v b, expectation (reference v) (primal v b) = 0)
    (paired : ∀ v b c, expectation (reference v) (fun r => primal v b r * dual v c r) =
      if b = c then 1 else 0)
    (coefficient : Vertex → Key → ℝ)
    (zeroOutside : ∀ v key, v ∉ vertices key → coefficient v key = 0)
    (target : Key → ℝ) (products : ∀ key, (∏ v ∈ vertices key, coefficient v key) = target key)
    (active : Finset Vertex) (requested : (site : ↥active) → Basis site.val) :
    let p := perturbedTables EdgesForLabels LabelOfEdge reference (fun v key => basisAt defaultBasis key v)
      dual coefficient
    (∀ v config, ∑ r, p v config r = 1) →
    (∑ point : State EdgesForLabels Value graph,
      productWeight (rootWeight EdgesForLabels p) point *
        ∏ site : ↥active, primal site.val (requested site)
          (responseState (model EdgesForLabels).toModel point site.val)) =
      partitionSum bidirected target active requested := by
  classical
  intro p normalized
  rw [mixed_expectation_eq_sign_average EdgesForLabels p normalized]
  calc
    _ = fieldFairMean (fun bits => ∏ site : ↥active, ∑ key : Key,
        (if compatible defaultBasis requested site key then coefficient site.val key else 0) *
          (chosenSign EdgesForLabels LabelOfEdge site.val key bits : ℝ)) := by
      congr 1
      funext bits
      apply Finset.prod_congr rfl
      intro site _
      unfold p perturbedTables
      change expectation (table (reference site.val) _ (dual site.val) _ _) _ = _
      rw [table_centered_dual_expectation _ _ _ _ _ _
        (primal_centered site.val) (paired site.val)]
      apply Finset.sum_congr rfl
      intro key _
      rw [localSign_eq]
      unfold compatible
      by_cases h : requested site = basisAt defaultBasis key site.val <;> simp [h]
    _ = _ := mean_eq_admissible_partition_sum active defaultBasis requested bidirected
      (fun _ connected => connected) coefficient zeroOutside target products

private theorem atom_mass {A : Type} [Fintype A] (weight : A → ℝ) (point : A) :
    finiteMass weight (fun other => other = point) = weight point := by
  classical
  unfold finiteMass
  rw [Finset.sum_eq_single point]
  · exact ite_eq_left rfl
  · intro other _ distinct
    exact ite_eq_right distinct
  · intro missing
    exact (missing (Finset.mem_univ point)).elim

/-- Mixed centered moment computed from the atoms of the actual SCM law. -/
noncomputable def centeredMoment (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
    [Fintype m.State] (primal : ∀ v, Basis v → ResponseTable Value graph v → ℝ)
    (active : Finset Vertex) (requested : (site : ↥active) → Basis site.val) : ℝ :=
  ∑ point : m.State, mass m.law (fun other => other = point) *
    ∏ site : ↥active, primal site.val (requested site)
      (responseState m.mechanism.toModel point site.val)

/-- An open neighborhood of partition coordinates is realized by positive
finite SCMs. The displayed equations concern the actual law of each SCM. -/
theorem open_positive_models_with_partition_moments
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (defaultBasis : ∀ v, Basis v)
    (reference : ∀ v, ResponseTable Value graph v → ℝ)
    (primal dual : ∀ v, Basis v → ResponseTable Value graph v → ℝ)
    (reference_positive : ∀ v r, 0 < reference v r)
    (reference_total : ∀ v, ∑ r, reference v r = 1)
    (primal_centered : ∀ v b, expectation (reference v) (primal v b) = 0)
    (dual_centered : ∀ v b, expectation (reference v) (dual v b) = 0)
    (paired : ∀ v b c, expectation (reference v) (fun r => primal v b r * dual v c r) =
      if b = c then 1 else 0) :
    ∃ box : Set (Key → ℝ), IsOpen box ∧ (0 : Key → ℝ) ∈ box ∧
      ∀ target ∈ box, ∃ (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
        (finite : Fintype m.State),
        (∀ tables : ResponseState Value graph,
          0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables)) ∧
        letI := finite
        ∀ active requested, centeredMoment bidirected m primal active requested =
          partitionSum bidirected target active requested := by
  classical
  let pivot (key : Key) := Classical.choose (label_admissible key).1
  have pivot_in_block (key : Key) : pivot key ∈ vertices key :=
    Classical.choose_spec (label_admissible key).1
  have fwd (e : Fin (Fintype.card (EdgeRoot bidirected Admissible Basis))) :
      bidirected (EdgesForLabels e).1 (EdgesForLabels e).2 :=
    (packed_endpoint_scope bidirected e).2.2.2
  have bwd (e : Fin (Fintype.card (EdgeRoot bidirected Admissible Basis))) :
      bidirected (EdgesForLabels e).2 (EdgesForLabels e).1 := symmetric _ _ (fwd e)
  obtain ⟨box, openBox, containsZero, realizes⟩ := open_box_of_positive_scms
    EdgesForLabels LabelOfEdge bidirected fwd bwd vertices pivot pivot_in_block reference
      (fun v key => basisAt defaultBasis key v) dual reference_positive reference_total dual_centered
  refine ⟨box, openBox, containsZero, ?_⟩
  intro target in_box
  obtain ⟨coefficient, zeroOutside, products, normalized, positive, fullSupport⟩ :=
    realizes target in_box
  let p := perturbedTables EdgesForLabels LabelOfEdge reference
    (fun v key => basisAt defaultBasis key v) dual coefficient
  let m := positiveModel EdgesForLabels bidirected fwd bwd p normalized positive
  refine ⟨m, (inferInstance : Fintype (State EdgesForLabels Value graph)), fullSupport, ?_⟩
  intro active requested
  rw [← centered_moment_eq_partition_sum bidirected reference defaultBasis primal dual
    primal_centered paired coefficient zeroOutside target products active requested normalized]
  unfold centeredMoment
  apply Finset.sum_congr rfl
  intro point _
  congr 1
  change mass (law EdgesForLabels p normalized positive) (fun other => other = point) = _
  rw [law_mass]
  exact atom_mass (productWeight (rootWeight EdgesForLabels p)) point

#print axioms centered_moment_eq_partition_sum
#print axioms open_positive_models_with_partition_moments

end CtfLean.EvidenceMixedMoments
