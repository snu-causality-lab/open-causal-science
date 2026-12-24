import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextRatios

/-! The numerical product of the computed parallel prefix ratios
telescopes to the kernel of the actual child-context SCM. -/

namespace CtfLean.PAGParallelFormula

open WorldTerms KernelSemantics FiniteExogenous PAGAncestralMarginal
open BowDownward LatentProjection SinkKernels PAGParallelPrefixMarginals PAGParallelContextRatios
open scoped BigOperators

variable {V : Type} {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}

private theorem empty_kernel (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (row : Valuation Value) : kernelMass model law (fun _ => False) row = 1 := by
  classical
  unfold kernelMass
  calc
    _ = eventMass law (fun _ => True) :=
      eventMass_eq_of_equivalence law _ _ (fun state => by simp)
    _ = 1 := law.normalized

variable [DecidableEq V] [∀ v, Fintype (Value v)]

noncomputable def parallelProduct
    (retained : Finset V) (bucketIndex : V → Nat) (recovered : Valuation Value → ℝ)
    (count : Nat) (treatment : V) (context : Nat → Value treatment) (row : Valuation Value) : ℝ :=
  ∏ i ∈ Finset.range count,
    prefixRatioFromOneKernel retained bucketIndex recovered i (setValue row treatment (context i))

/-- On success the prefix product is the joint kernel evaluation of the
model with the hard input of each retained child captured at its own level. -/
theorem parallel_product_eq_context_kernel
    (diagram : Diagram V) (parents : ∀ p x, graph.parent p x ↔ diagram.directed p x)
    (retained : Finset V) (bucketIndex : V → Nat)
    (topological : ∀ p x, p ∈ retained → x ∈ retained → diagram.directed p x →
      bucketIndex p ≤ bucketIndex x)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compatible : ∀ left right, Nonadjacent (Spouses diagram) left right →
      Independent (KernelFactorization.mass law) (model.stateBlock left) (model.stateBlock right))
    (positive : ∀ row, 0 < observedMass model.toModel law row)
    (recovered : Valuation Value → ℝ) (oneKernel : recovered = kernelMass model.toModel law (· ∈ retained))
    (count : Nat) (complete : ∀ x ∈ retained, bucketIndex x < count)
    (treatment : V) (excluded : treatment ∉ retained) (level : V → Value treatment)
    (context : Nat → Value treatment)
    (agrees : ∀ i < count, ∀ x, touches diagram (orderedPrefix retained bucketIndex (i + 1))
      (orderedPrefix retained bucketIndex i) x → graph.parent treatment x → level x = context i)
    (row : Valuation Value) :
    parallelProduct retained bucketIndex recovered count treatment context row =
      kernelMass (withTreatmentSlots model treatment level).toModel law (· ∈ retained) row := by
  let segment := orderedPrefix retained bucketIndex
  let contextual := (withTreatmentSlots model treatment level).toModel
  let P := fun n => parallelProduct retained bucketIndex recovered n treatment context row
  let Q := fun n => kernelMass contextual law (· ∈ segment n) row
  have same : ∀ n ≤ count, P n = Q n ∧ 0 < Q n := by
    intro n
    induction n with
    | zero =>
      intro _
      have nil : (· ∈ segment 0) = fun _ => False := by
        funext x
        simp [segment, orderedPrefix]
      have one : Q 0 = 1 := by
        change kernelMass contextual law (· ∈ segment 0) row = 1
        rw [nil]
        exact empty_kernel contextual law row
      rw [one]
      exact ⟨Finset.prod_empty, zero_lt_one⟩
    | succ i ih =>
      intro within
      have less : i < count := Nat.lt_of_succ_le within
      obtain ⟨previous, contextPositive⟩ := ih (Nat.le_of_lt less)
      have grows : segment i ⊆ segment (i + 1) := by
        intro x included
        obtain ⟨kept, before⟩ := Finset.mem_filter.mp included
        exact Finset.mem_filter.mpr ⟨kept, before.trans (Nat.lt_succ_self i)⟩
      have later : treatment ∉ segment (i + 1) := fun h => excluded (Finset.mem_filter.mp h).1
      have ratio := contextual_prefix_ratio diagram model law compatible treatment level row
        (segment (i + 1)) (segment i) grows later (context i) (agrees i less)
        (positive _) contextPositive
      have ordinary := (prefix_ratio_correct_with_positive_denominator diagram parents retained
        bucketIndex topological model.toModel law positive recovered oneKernel i (setValue row treatment
          (context i))).1
      have step : P (i + 1) = P i * (Q (i + 1) / Q i) := by
        change (∏ j ∈ Finset.range (i + 1),
          prefixRatioFromOneKernel retained bucketIndex recovered j (setValue row treatment (context j)))
          = P i * (Q (i + 1) / Q i)
        rw [Finset.prod_range_succ, ordinary, ratio.1]
        rfl
      refine ⟨?_, ratio.2⟩
      rw [step, previous, mul_comm, div_mul_cancel₀ _ contextPositive.ne']
  have full : segment count = retained :=
    Finset.filter_eq_self.mpr complete
  have joint := (same count (Nat.le_refl _)).1
  change P count = kernelMass contextual law (· ∈ segment count) row at joint
  rw [full] at joint
  exact joint

#print axioms parallel_product_eq_context_kernel

end CtfLean.PAGParallelFormula
