import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableIdentify
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifySuppliedExperiments

/-! Pick the first supplied experiment which provides an ordinary kernel.
The returned experiment has a trace on the actual causal graph. -/

namespace CtfLean.ExecutableIdentifySupplied

open IntrinsicSinks IntrinsicKernelPath IntrinsicSource IdentifyTrace RestrictedTauKernels
open ExecutableIdentify

variable {V : Type} [DecidableEq V] {Experiment : Type}
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

/-- Search the supplied experiments in their input order. -/
def firstAvailable (table : EdgeTable V) (vertices : List V) (experimentIDs : List Experiment)
    (experiments : Experiment → List V) (target : List V) : Option Experiment :=
  experimentIDs.find? (fun q => identify table vertices (experiments q) target)

theorem identify_on_actual_graph (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) (source target : List V) :
    identify table vertices source target = true ↔
      Intrinsic (ambient graph bidirected) (asSet source) (asSet target) := by
  have rankIncreases : ∀ ⦃x y⦄, table.graph.directed x y → graph.rank x < graph.rank y := by
    intro x y edge
    rw [sameGraph] at edge
    exact graph.parentBefore edge
  simpa only [sameGraph] using identify_eq_true_iff_intrinsic table vertices covers graph.rank
    rankIncreases source target

/-- The experiment search returns an index exactly for supplied intrinsic
blocks. An empty experiment list cannot return an index. -/
theorem firstAvailable_spec (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) (experimentIDs : List Experiment)
    (complete : ∀ q, q ∈ experimentIDs) (experiments : Experiment → List V) (target : List V) :
    (firstAvailable table vertices experimentIDs experiments target).isSome = true ↔
      IsSuppliedIntrinsic graph bidirected experiments (asSet target) := by
  rw [firstAvailable, List.isSome_find?, List.any_eq_true]
  constructor
  · rintro ⟨q, _, yes⟩
    exact ⟨q, (identify_on_actual_graph table sameGraph vertices covers (experiments q) target).mp yes⟩
  · rintro ⟨q, intrinsic⟩
    exact ⟨q, complete q, (identify_on_actual_graph table sameGraph vertices covers (experiments q) target).mpr intrinsic⟩

/-- The source returned by the computation itself is eligible and accepted,
so it can be used to construct the verified input-kernel expression. -/
theorem firstAvailable_some_has_trace (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) (experimentIDs : List Experiment)
    (experiments : Experiment → List V) (target : List V) {q : Experiment}
    (selected : firstAvailable table vertices experimentIDs experiments target = some q) :
    q ∈ experimentIDs ∧ (∀ x ∈ target, x ∈ experiments q) ∧ ∃ reductions,
      Run (ambient graph bidirected) (asSet (experiments q)) (asSet target) true reductions := by
  unfold firstAvailable at selected
  have accepts := List.find?_some selected
  have intrinsic := (identify_eq_true_iff_intrinsic table vertices covers graph.rank
      (by intro _ _ edge; rw [sameGraph] at edge; exact graph.parentBefore edge) (experiments q) target).mp accepts
  have eligible : ∀ x ∈ target, x ∈ experiments q := intrinsic_subset_initial intrinsic
  have connected : District table.graph (asSet target) (asSet target) := by
    obtain ⟨_, _, _, district⟩ := intrinsic
    exact district_induces_district district
  obtain ⟨reductions, trace⟩ := identify_has_trace table vertices covers (experiments q) target eligible connected
  rw [sameGraph, accepts] at trace
  exact ⟨List.mem_of_find?_eq_some selected, eligible, reductions, trace⟩

#print axioms identify_on_actual_graph
#print axioms firstAvailable_spec
#print axioms firstAvailable_some_has_trace

end CtfLean.ExecutableIdentifySupplied
