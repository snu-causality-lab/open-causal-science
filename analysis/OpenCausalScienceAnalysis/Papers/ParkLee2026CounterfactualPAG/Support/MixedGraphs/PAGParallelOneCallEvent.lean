import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelFormula
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextEvent

/-! The final sum of the parallel formula evaluates the original typed
counterfactual outcome event, using the ordinary kernel recovered once. -/

namespace CtfLean.PAGParallelOneCallEvent

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous FiniteEventSums
open PAGKernelNormalization PAGAncestralMarginal SinkKernels BowDownward LatentProjection
open PAGParallelAncestry PAGParallelSharedBlocks PAGParallelPrefixMarginals PAGParallelContextRatios
open PAGParallelFormula PAGParallelContextEvent PAGParallelQuotientSupport PAGParallelRefinementProvenance
open scoped BigOperators

variable {V : Type} {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
variable [DecidableEq V] [∀ v, Fintype (Value v)] {k : Nat} {B : V → Type}

set_option maxHeartbeats 1000000 in
private theorem marginal_is_outcome_mass (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (retained : Finset V) (outcome : V) (kept : outcome ∈ retained) (row : Valuation Value) :
    marginalOver (retained.erase outcome) (kernelMass model law (· ∈ retained)) row =
      mass law (fun state => runHard model state (clampOutside (· ∈ retained) row) outcome = row outcome) := by
  classical
  let removed := retained.erase outcome
  let Rows := (x : ↥removed) → Value x.val
  let clamp : HardIntervention Value := fun x => if x ∈ retained then none else some (row x)
  let observed (state : State) := runHard model state clamp outcome = row outcome
  let others (state : State) : Rows := fun v => runHard model state clamp v.val
  let piece (labels : Rows) (state : State) : Prop := observed state ∧ others state = labels
  have kernelAt (labels : Rows) : kernelMass model law (· ∈ retained) (replaceRetained removed row labels) =
      mass law (piece labels) := by
    unfold kernelMass mass
    refine @eventMass_eq_of_equivalence State ℝ _ _ _ _ law _ _
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
    intro state
    have sameClamp (decideRetained : DecidablePred (· ∈ retained)) :
        @clampOutside V Value (· ∈ retained) decideRetained (replaceRetained removed row labels) = clamp := by
      funext x
      by_cases present : x ∈ retained
      · simp only [clamp, clampOutside, present, ite_true]
      · have absent : x ∉ removed := fun included => present (Finset.mem_erase.mp included).2
        simp only [clamp, clampOutside, present, ite_false, replaceRetained, dite_eq_right absent]
    rw [sameClamp]
    constructor
    · intro fits
      refine ⟨?_, ?_⟩
      · have outside : outcome ∉ removed := Finset.notMem_erase _ _
        simpa only [observed, replaceRetained, dite_eq_right outside] using fits outcome kept
      · funext x
        have present := x.property
        simpa only [others, replaceRetained, dite_eq_left present] using fits x.val (Finset.mem_erase.mp present).2
    · intro fits x inside
      by_cases chosen : x = outcome
      · subst x
        have outside : outcome ∉ removed := Finset.notMem_erase _ _
        simpa only [observed, replaceRetained, dite_eq_right outside] using fits.1
      · have present : x ∈ removed := Finset.mem_erase.mpr ⟨chosen, inside⟩
        simpa only [others, replaceRetained, dite_eq_left present] using congrFun fits.2 ⟨x, present⟩
  have split := eventMass_eq_sum_of_disjoint law (Finset.univ : Finset Rows).toList observed piece
    (Finset.nodup_toList _) (by
      intro state
      exact ⟨fun yes => ⟨others state, Finset.mem_toList.mpr (Finset.mem_univ _), yes, rfl⟩,
        fun h => h.choose_spec.2.1⟩)
    (fun _ _ _ _ _ left right => left.2.symm.trans right.2)
  rw [Finset.sum_map_toList] at split
  have sumEq : marginalOver removed (kernelMass model law (· ∈ retained)) row =
      mass law observed := by
    unfold marginalOver
    rw [split]
    apply Finset.sum_congr
    · ext labels
      simp
    · intro labels _
      exact kernelAt labels
  change marginalOver removed (kernelMass model law (· ∈ retained)) row = _
  rw [sumEq]
  have sameClamp (decideRetained : DecidablePred (· ∈ retained)) :
      @clampOutside V Value (· ∈ retained) decideRetained row = clamp := by
    funext x
    by_cases present : x ∈ retained <;> simp [clamp, clampOutside, present]
  rw [sameClamp]

set_option maxHeartbeats 1500000 in
/-- Equation (parallel formula), at an arbitrary row for coordinates
outside the retained set. The successful prefix-pc test supplies
agreement on the actual districts touching each newly added bucket. -/
theorem one_ordinary_kernel_recovers_parallel_event
    (query : ParallelQuery Value k)
    (blocks : Blocks query.plan B) (possible : V → V → Prop)
    (stable : StableSignatures blocks possible)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (diagram : Diagram V) (parents : ∀ p x, graph.parent p x ↔ diagram.directed p x)
    (retained : Finset V) (representatives : RetainedRepresentatives query blocks possible retained)
    (bucketIndex : V → Nat) (count : Nat) (complete : ∀ x ∈ retained, bucketIndex x < count)
    (topological : ∀ p x, p ∈ retained → x ∈ retained → diagram.directed p x →
      bucketIndex p ≤ bucketIndex x)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compatible : ∀ left right, Nonadjacent (Spouses diagram) left right →
      Independent (mass law) (model.stateBlock left) (model.stateBlock right))
    (positive : ∀ row, 0 < observedMass model.toModel law row)
    (recovered : Valuation Value → ℝ) (oneKernel : recovered = kernelMass model.toModel law (· ∈ retained))
    (excluded : query.treatment ∉ retained) (level : V → Value query.treatment)
    (hardLabelMatches : ∀ x hx, graph.parent query.treatment x →
      level x = PAGParallelRefinement.hardLabel query (representatives.representative x hx).val)
    (context : Nat → Value query.treatment)
    (agrees : ∀ i < count, ∀ x, touches diagram (orderedPrefix retained bucketIndex (i + 1))
      (orderedPrefix retained bucketIndex i) x → graph.parent query.treatment x → level x = context i)
    (row : Valuation Value) :
    marginalOver (retained.erase query.outcome)
        (parallelProduct retained bucketIndex recovered count query.treatment context)
        (setValue row query.outcome query.outcomeValue) =
      mass law (fun state => worldEventHolds (runWorld (runHard model.toModel state) query.plan) [query.atom]) := by
  classical
  let fixed := setValue row query.outcome query.outcomeValue
  let contextual := (withTreatmentSlots model query.treatment level).toModel
  have present : query.outcome ∈ retained := (representatives.retained_iff query.outcome).mpr
    ⟨(queriedCopy query).2, .refl _⟩
  have kernel : parallelProduct retained bucketIndex recovered count query.treatment context =
      kernelMass contextual law (· ∈ retained) := by
    funext evaluationRow
    exact parallel_product_eq_context_kernel diagram parents retained bucketIndex topological model law
      compatible positive recovered oneKernel count complete query.treatment excluded level context agrees evaluationRow
  rw [kernel, marginal_is_outcome_mass contextual law retained query.outcome present]
  unfold mass
  apply eventMass_eq_of_equivalence
  intro state
  change (runHard contextual state (clampOutside (· ∈ retained) fixed) query.outcome = fixed query.outcome) ↔ _
  rw [← single_block_parallel_outcome query blocks possible stable restricts retained representatives model state
    level hardLabelMatches fixed, show fixed query.outcome = query.outcomeValue from setValue_same _ _ _]
  constructor
  · intro yes atom member
    rcases List.mem_singleton.mp member with rfl
    exact yes
  · intro yes
    exact yes query.atom (List.mem_singleton.mpr rfl)

#print axioms one_ordinary_kernel_recovers_parallel_event

end CtfLean.PAGParallelOneCallEvent
