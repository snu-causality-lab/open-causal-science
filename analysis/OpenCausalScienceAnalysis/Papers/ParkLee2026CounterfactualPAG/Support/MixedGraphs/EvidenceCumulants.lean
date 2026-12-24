import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceMixedMoments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CombinatorialCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformCenteredBasis

/-! Interpreting the open family of SCMs by the moment–cumulant equations
on all nonempty subsets, including disconnected subsets. -/

namespace CtfLean.EvidenceCumulants

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels EvidenceMixedMoments CombinatorialCumulants
open LocalResponseTables
open scoped BigOperators

variable {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex]
variable {Value Basis : Vertex → Type} {graph : Graph Vertex}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, Fintype (Basis v)] [∀ v, DecidableEq (Basis v)]
variable (bidirected : Vertex → Vertex → Prop)

local notation "Key" => Label (Connected bidirected) Basis

/-- All centered mixed moments of each realizing SCM determine a unique
cumulant family through the partition equations. Its connected entries
are the specified coordinates, and its disconnected entries vanish. -/
theorem open_positive_models_with_cumulants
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
        HasCumulants (centeredMoment bidirected m primal) (zeroExtend target) ∧
          (∀ coordinates, HasCumulants (centeredMoment bidirected m primal) coordinates →
            coordinates = zeroExtend target) := by
  obtain ⟨box, openBox, containsZero, realizes⟩ := open_positive_models_with_partition_moments
    bidirected symmetric defaultBasis reference primal dual reference_positive reference_total
    primal_centered dual_centered paired
  refine ⟨box, openBox, containsZero, ?_⟩
  intro target target_in
  obtain ⟨m, finite, fullSupport, moments⟩ := realizes target target_in
  let _ := finite
  have cumulants : HasCumulants (centeredMoment bidirected m primal) (zeroExtend target) := by
    constructor
    · intro requested
      have empty_not_connected : ¬ Connected bidirected (∅ : Finset Vertex) :=
        fun h => Finset.not_nonempty_empty h.1
      simp only [zeroExtend, dite_eq_right empty_not_connected]
    · intro active requested _
      exact (partitionMoment_zeroExtend target active requested).trans (moments active requested).symm
  exact ⟨m, finite, fullSupport, cumulants, fun other h => cumulants_unique h cumulants⟩

variable [∀ v, Fintype (Value v)] [∀ v, Nonempty (Value v)]

omit [Fintype Vertex] [DecidableEq Vertex] [∀ v, Fintype (Basis v)] [∀ v, DecidableEq (Basis v)] in
theorem two_response_tables (at_least_two : ∀ v, 1 < Fintype.card (Value v)) (v : Vertex) :
    1 < Fintype.card (ResponseTable Value graph v) := by
  let constantTable (value : Value v) : ResponseTable Value graph v := fun _ => value
  have injective : Function.Injective constantTable := by
    intro x y equal
    let parents : ParentValues Value graph v := fun p _ => Classical.choice (inferInstance : Nonempty (Value p))
    exact congrFun equal parents
  exact (at_least_two v).trans_le (Fintype.card_le_of_injective constantTable injective)

section UniformBasis

open UniformCenteredBasis

variable [∀ v, DecidableEq (ResponseTable Value graph v)]

/-- The uniform reference used in the manuscript admits an explicit centered
basis. At least two values of each variable guarantee a basis index at every
vertex, as required for defaults outside a label's block. -/
theorem open_uniform_cumulants
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (base : (v : Vertex) → ResponseTable Value graph v) :
    let B := fun v => Index (base v)
    ∃ box : Set (Label (Connected bidirected) B → ℝ),
      IsOpen box ∧ (0 : Label (Connected bidirected) B → ℝ) ∈ box ∧
      ∀ target ∈ box, ∃ (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
        (finite : Fintype m.State),
        (∀ tables : ResponseState Value graph,
          0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables)) ∧
        letI := finite
        cumulants (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (base v))) =
          zeroExtend target := by
  let defaultBasis (v : Vertex) : Index (base v) :=
    Classical.choice (index_nonempty (base v) (two_response_tables at_least_two v))
  obtain ⟨box, openBox, containsZero, realizes⟩ := open_positive_models_with_cumulants bidirected symmetric
    defaultBasis (fun _ => uniform) (fun v => UniformCenteredBasis.primal (base v))
    (fun v => UniformCenteredBasis.dual (base v))
    (fun v => uniform_positive (base v)) (fun v => uniform_total (base v))
    (fun v => primal_centered (base v)) (fun v => dual_centered (base v)) (fun v => dual_pairing (base v))
  refine ⟨box, openBox, containsZero, ?_⟩
  intro target target_in
  obtain ⟨m, finite, fullSupport, family, _⟩ := realizes target target_in
  exact ⟨m, finite, fullSupport, cumulants_eq_of_partition_moments family⟩

end UniformBasis

omit [Fintype Vertex] [DecidableEq Vertex] [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, Fintype (Basis v)] [∀ v, DecidableEq (Basis v)]
  [∀ v, Fintype (Value v)] [∀ v, Nonempty (Value v)] in
theorem positive_of_full_response_support
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
    (fullSupport : ∀ tables : ResponseState Value graph,
      0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables))
    (event : ResponseState Value graph → Prop) (nonempty : ∃ tables, event tables) :
    0 < mass m.law (fun point => event (responseState m.mechanism.toModel point)) := by
  classical
  obtain ⟨tables, member⟩ := nonempty
  refine (fullSupport tables).trans_le ?_
  exact @eventMass_le_of_implication m.State ℝ _ _ _ _ m.law _ _
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
    (fun _ h => h.symm ▸ member)

#print axioms open_uniform_cumulants
#print axioms positive_of_full_response_support
#print axioms open_positive_models_with_cumulants
#print axioms two_response_tables

end CtfLean.EvidenceCumulants
