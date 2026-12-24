import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGKernelNormalization
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NestedReachabilityKernelPath

/-! The multivalued ordinary marginal over an ancestral restriction
is exactly the kernel after the corresponding hard intervention. -/

namespace CtfLean.PAGAncestralMarginal

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization FiniteEventSums
open BowDownward LatentProjection MaximalProjectionCompletion ReachableAridClosures
open NestedIntrinsicClosure PAGKernelNormalization
open scoped BigOperators

variable {V : Type} {Value : V → Type} {graph : Graph V} {State : Type}
variable [∀ v, Fintype (Value v)]

noncomputable def marginalOver (removed : Finset V) (kernel : Valuation Value → ℝ) : Valuation Value → ℝ := by
  classical
  exact fun row => ∑ labels : (x : ↥removed) → Value x.val, kernel (replaceRetained removed row labels)

private noncomputable def intervention (kept : Finset V) (row : Valuation Value) : HardIntervention Value := by
  classical
  exact fun v => if v ∈ kept then none else some (row v)

omit [(v : V) → Fintype (Value v)] in
private theorem intervention_matches_clamp (kept : Finset V) (row : Valuation Value)
    (decideKept : DecidablePred (fun x => x ∈ kept)) :
    @clampOutside V Value (fun x => x ∈ kept) decideKept row = intervention kept row := by
  classical
  funext x
  by_cases saved : x ∈ kept <;> simp only [clampOutside, intervention, saved, ite_true, ite_false]

omit [(v : V) → Fintype (Value v)] in
private theorem same_ancestral_solution (diagram : Diagram V)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    {current keep : Finset V} (ancestral : RandomAncestral diagram (fun v => v ∈ current) (fun v => v ∈ keep))
    (model : Model Value State graph) (state : State) (row : Valuation Value) (x : V) (wanted : x ∈ keep) :
    runHard model state (intervention current row) x = runHard model state (intervention keep row) x := by
  classical
  revert wanted
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun v => v ∈ keep → runHard model state (intervention current row) v =
      runHard model state (intervention keep row) v) x ?_
  intro child smaller childKept
  have childCurrent := ancestral.1 child childKept
  rw [runHard, runHard]
  simp only [intervention, childKept, childCurrent, ite_true]
  apply congrArg (model.mechanism child state)
  funext parent edge
  by_cases still : parent ∈ current
  · have parentKept := ancestral.2 parent child still childKept
      (.tail (.refl parent) ⟨still, childCurrent, (parents parent child).mp edge⟩)
    exact smaller parent (graph.parentBefore edge) parentKept
  · have gone : parent ∉ keep := fun kept => still (ancestral.1 parent kept)
    rw [runHard, runHard]
    simp only [intervention, still, gone, ite_false]

theorem ancestral_marginal_eq_hard_kernel [DecidableEq V] (diagram : Diagram V)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    {current keep : Finset V} (ancestral : RandomAncestral diagram (fun v => v ∈ current) (fun v => v ∈ keep))
    (model : Model Value State graph) (law : FiniteLaw State ℝ) :
    marginalOver (current \ keep) (kernelMass model law (fun v => v ∈ current)) =
      kernelMass model law (fun v => v ∈ keep) := by
  classical
  funext row
  let removed := current \ keep
  let Label := (v : ↥removed) → Value v.val
  let baseline (state : State) := ∀ x ∈ keep, runHard model state (intervention current row) x = row x
  let findLabel (state : State) : Label := fun v => runHard model state (intervention current row) v.val
  let part (labels : Label) (state : State) : Prop := baseline state ∧ findLabel state = labels
  have keepMass : kernelMass model law (fun v => v ∈ keep) row = mass law baseline := by
    unfold kernelMass
    exact @eventMass_eq_of_equivalence State ℝ _ _ _ _ law _ _
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) (fun state => by
      rw [intervention_matches_clamp]
      change (∀ x ∈ keep, runHard model state (intervention keep row) x = row x) ↔ baseline state
      constructor <;> intro good x hx
      · rw [same_ancestral_solution diagram parents ancestral model state row x hx]
        exact good x hx
      · rw [← same_ancestral_solution diagram parents ancestral model state row x hx]
        exact good x hx)
  have pieces (a : Label) : kernelMass model law (fun v => v ∈ current) (replaceRetained removed row a) =
      mass law (part a) := by
    unfold kernelMass
    exact @eventMass_eq_of_equivalence State ℝ _ _ _ _ law _ _
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) (fun state => by
      rw [intervention_matches_clamp]
      have sameClamp : intervention current (replaceRetained removed row a) = intervention current row := by
        funext x
        by_cases inCurrent : x ∈ current
        · simp only [intervention, inCurrent, ite_true]
        · have notRemoved : x ∉ removed := fun inside => inCurrent (Finset.mem_sdiff.mp inside).1
          simp only [intervention, inCurrent, ite_false, replaceRetained, dite_eq_right notRemoved]
      rw [sameClamp]
      constructor
      · intro fits
        refine ⟨?_, ?_⟩
        · intro x wanted
          have notRemoved : x ∉ removed := fun inside => (Finset.mem_sdiff.mp inside).2 wanted
          simpa only [replaceRetained, dite_eq_right notRemoved] using fits x (ancestral.1 x wanted)
        · funext x
          have inCurrent := (Finset.mem_sdiff.mp x.property).1
          simpa only [findLabel, replaceRetained, dite_eq_left x.property] using fits x.val inCurrent
      · rintro ⟨fits, what⟩ x inCurrent
        by_cases wanted : x ∈ keep
        · have notRemoved : x ∉ removed := fun inside => (Finset.mem_sdiff.mp inside).2 wanted
          simpa only [replaceRetained, dite_eq_right notRemoved] using fits x wanted
        · have belongs : x ∈ removed := Finset.mem_sdiff.mpr ⟨inCurrent,wanted⟩
          simpa only [replaceRetained, dite_eq_left belongs, findLabel] using congrFun what ⟨x,belongs⟩)
  have total := eventMass_eq_sum_of_disjoint law (Finset.univ : Finset Label).toList baseline part
    (Finset.nodup_toList _) (by
      intro state
      exact ⟨fun known => ⟨findLabel state, Finset.mem_toList.mpr (Finset.mem_univ _), known, rfl⟩,
        fun ⟨_, _, h, _⟩ => h⟩)
    (fun _ _ _ _ _ left right => left.2.symm.trans right.2)
  rw [Finset.sum_map_toList] at total
  unfold marginalOver
  rw [keepMass, total]
  apply Finset.sum_congr
  · ext labels
    simp
  · intro labels _
    exact pieces labels

#print axioms ancestral_marginal_eq_hard_kernel

end CtfLean.PAGAncestralMarginal
