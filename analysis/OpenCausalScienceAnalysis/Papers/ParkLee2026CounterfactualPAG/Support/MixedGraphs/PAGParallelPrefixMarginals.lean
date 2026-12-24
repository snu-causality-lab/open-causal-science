import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGAncestralMarginal

/-! The numerator and denominator of every substituted prefix ratio
in the parallel formula come from one recovered ordinary kernel. -/

namespace CtfLean.PAGParallelPrefixMarginals

open WorldTerms KernelSemantics BowDownward NestedIntrinsicClosure ReachableAridClosures
open PAGAncestralMarginal

variable {V : Type} {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
variable [DecidableEq V] [∀ v, Fintype (Value v)]

def orderedPrefix (retained : Finset V) (bucketIndex : V → Nat) (count : Nat) : Finset V :=
  retained.filter (fun x => bucketIndex x < count)

omit [DecidableEq V] [∀ v, Fintype (Value v)] in
theorem ordered_prefix_is_ancestral (diagram : Diagram V) (retained : Finset V) (bucketIndex : V → Nat)
    (topological : ∀ p x, p ∈ retained → x ∈ retained → diagram.directed p x →
      bucketIndex p ≤ bucketIndex x) (count : Nat) :
    RandomAncestral diagram (· ∈ retained) (· ∈ orderedPrefix retained bucketIndex count) := by
  have along {p x : V} (path : Ancestor (WithinDirected diagram (· ∈ retained)) p x) :
      bucketIndex p ≤ bucketIndex x := by
    induction path with
    | refl => exact Nat.le_refl _
    | tail _ edge ih => exact Nat.le_trans ih (topological _ _ edge.1 edge.2.1 edge.2.2)
  refine ⟨fun _ here => (Finset.mem_filter.mp here).1, ?_⟩
  intro p x inP child path
  exact Finset.mem_filter.mpr ⟨inP, Nat.lt_of_le_of_lt (along path) (Finset.mem_filter.mp child).2⟩

noncomputable def prefixMarginalFromOneKernel
    (retained : Finset V) (bucketIndex : V → Nat) (recovered : Valuation Value → ℝ)
    (count : Nat) : Valuation Value → ℝ :=
  marginalOver (retained \ orderedPrefix retained bucketIndex count) recovered

theorem all_prefix_marginals_from_one_kernel (diagram : Diagram V)
    (parents : ∀ p x, graph.parent p x ↔ diagram.directed p x)
    (retained : Finset V) (bucketIndex : V → Nat)
    (topological : ∀ p x, p ∈ retained → x ∈ retained → diagram.directed p x →
      bucketIndex p ≤ bucketIndex x)
    (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (recovered : Valuation Value → ℝ)
    (oneKernel : recovered = kernelMass model law (· ∈ retained)) (count : Nat) :
    prefixMarginalFromOneKernel retained bucketIndex recovered count =
      kernelMass model law (· ∈ orderedPrefix retained bucketIndex count) := by
  rw [oneKernel]
  exact ancestral_marginal_eq_hard_kernel diagram parents
    (ordered_prefix_is_ancestral diagram retained bucketIndex topological count) model law

noncomputable def prefixRatioFromOneKernel
    (retained : Finset V) (bucketIndex : V → Nat) (recovered : Valuation Value → ℝ)
    (count : Nat) (row : Valuation Value) : ℝ :=
  prefixMarginalFromOneKernel retained bucketIndex recovered (count + 1) row /
    prefixMarginalFromOneKernel retained bucketIndex recovered count row

/-- The result applies at any substituted full row, including the row
chosen for each prefix by the visible-treatment context test. -/
theorem prefix_ratio_correct_with_positive_denominator (diagram : Diagram V)
    (parents : ∀ p x, graph.parent p x ↔ diagram.directed p x)
    (retained : Finset V) (bucketIndex : V → Nat)
    (topological : ∀ p x, p ∈ retained → x ∈ retained → diagram.directed p x →
      bucketIndex p ≤ bucketIndex x)
    (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (positive : ∀ row, 0 < observedMass model law row)
    (recovered : Valuation Value → ℝ)
    (oneKernel : recovered = kernelMass model law (· ∈ retained))
    (count : Nat) (row : Valuation Value) :
    prefixRatioFromOneKernel retained bucketIndex recovered count row =
      kernelMass model law (· ∈ orderedPrefix retained bucketIndex (count + 1)) row /
        kernelMass model law (· ∈ orderedPrefix retained bucketIndex count) row ∧
      0 < prefixMarginalFromOneKernel retained bucketIndex recovered count row := by
  have prefixEq := all_prefix_marginals_from_one_kernel diagram parents retained bucketIndex topological
    model law recovered oneKernel
  refine ⟨?_, ?_⟩
  · unfold prefixRatioFromOneKernel
    rw [prefixEq (count + 1), prefixEq count]
  · rw [prefixEq count]
    exact positive_kernel_of_positive_observation model law _ row (positive row)

#print axioms all_prefix_marginals_from_one_kernel
#print axioms prefix_ratio_correct_with_positive_denominator

end CtfLean.PAGParallelPrefixMarginals
