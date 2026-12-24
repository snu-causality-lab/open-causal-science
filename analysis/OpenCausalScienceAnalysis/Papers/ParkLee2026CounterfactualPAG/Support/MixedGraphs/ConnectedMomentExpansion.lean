import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockPartitionWeights
import Mathlib.Data.Fintype.Powerset

/-! Convert the centered-dual mixed moment to a sum indexed by its
matching labeled connected partitions. -/

namespace CtfLean.ConnectedMomentExpansion

open EdgeSignMoments BlockSelectionExpansion BlockPartitionWeights
open scoped BigOperators

variable {Site Vertex Label K : Type*} {n : Nat}
variable [Fintype Site] [Fintype Label] [DecidableEq Site] [DecidableEq Vertex] [DecidableEq Label]
variable [Field K] [CharZero K]

theorem mean_eq_matched_partition_sum
    (edges : Edges Vertex n) (label : Fin n → Label)
    (place : Site → Vertex) (distinct : Function.Injective place)
    (block : Label → Finset Vertex)
    (endpoints : ∀ e, (edges e).1 ∈ block (label e) ∧ (edges e).2 ∈ block (label e))
    (connected : ∀ key v w, v ∈ block key → w ∈ block key →
      ReachableUsing edges (fun e => label e = key) v w)
    (coefficient : Vertex → Label → K)
    (zeroOutside : ∀ vertex key, vertex ∉ block key → coefficient vertex key = 0)
    (target : Label → K) (productOnBlock : ∀ key, (∏ v ∈ block key, coefficient v key) = target key)
    (compatible : Site → Label → Prop) :
    letI : ∀ site key, Decidable (compatible site key) := fun _ _ => Classical.propDecidable _
    letI : DecidablePred (MatchedPartition place block compatible) := fun _ => Classical.propDecidable _
    fieldFairMean (fun bits =>
      ∏ site, ∑ key, (if compatible site key then coefficient (place site) key else 0) *
        (chosenSign edges label (place site) key bits : K)) =
      ∑ partition : {labels : Finset Label // MatchedPartition place block compatible labels},
        ∏ key ∈ partition.val, target key := by
  classical
  let selected (site : Site) (key : Label) :=
    if compatible site key then coefficient (place site) key else 0
  have support (site : Site) (key : Label) (outside : place site ∉ block key) :
      selected site key = 0 := by simp [selected, zeroOutside _ _ outside]
  change fieldFairMean (fun bits => ∏ site, ∑ key, selected site key *
    (chosenSign edges label (place site) key bits : K)) = _
  rw [expand_selected_block_products edges label place distinct block endpoints connected selected support]
  trans ∑ choice : Site → Label,
    if MatchedChoice place block compatible choice then
      ∏ key ∈ usedLabels choice, target key else 0
  · apply Finset.sum_congr rfl
    intro choice _
    by_cases good : (∀ site, place site ∈ block (choice site)) ∧ WholeSelection (choiceFiber place choice) block
    · rw [ite_eq_left good]
      have monomial := dual_matched_monomial place distinct choice block good.1 good.2
        coefficient target productOnBlock (fun site => compatible site (choice site))
      simpa [MatchedChoice, good.1, good.2, selected] using monomial
    · have notMatched : ¬ MatchedChoice place block compatible choice :=
        fun h => good ⟨h.1, h.2.1⟩
      rw [ite_eq_right good, ite_eq_right notMatched]
  · let equiv := matched_choice_equiv_partition place block compatible distinct
    trans ∑ choice : {assignment : Site → Label // MatchedChoice place block compatible assignment},
      ∏ key ∈ usedLabels choice.val, target key
    · rw [← Finset.sum_filter]
      have allChoices :
          (Finset.univ : Finset {assignment : Site → Label // MatchedChoice place block compatible assignment}) =
            (Finset.univ : Finset (Site → Label)).subtype (MatchedChoice place block compatible) := by
        ext choice
        simp
      rw [allChoices]
      exact (Finset.sum_subtype_eq_sum_filter
        (s := (Finset.univ : Finset (Site → Label)))
        (p := MatchedChoice place block compatible)
        (fun choice => ∏ key ∈ usedLabels choice, target key)).symm
    · exact Finset.sum_equiv equiv (fun _ => by simp) (fun _ _ => rfl)

#print axioms mean_eq_matched_partition_sum

end CtfLean.ConnectedMomentExpansion
