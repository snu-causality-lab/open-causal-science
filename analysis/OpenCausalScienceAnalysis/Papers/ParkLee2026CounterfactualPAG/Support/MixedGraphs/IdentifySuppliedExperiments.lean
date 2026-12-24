import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifyTrace
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RestrictedTauKernels

/-! Identify's test on all supplied experiments is equivalent to supplied
intrinsic membership. Experiments omitting a target vertex are skipped. -/

namespace CtfLean.IdentifySuppliedExperiments

open IntrinsicSinks IntrinsicKernelPath IntrinsicSource RestrictedTauKernels IdentifyTrace

variable {V : Type} [Fintype V] {Experiment : Type}
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

private theorem ambient_identify_trace {source target : Vertices V} {answer : Bool} {reductions : Nat}
    (included : ∀ v, target v → source v)
    (connected : District (ambient graph bidirected) target target)
    (trace : Run (ambient graph bidirected) source target answer reductions) :
    answer = true ↔ Intrinsic (ambient graph bidirected) source target := by
  classical
  exact trace_succeeds_iff_intrinsic included connected graph.rank
    (by intro _ _ edge; exact graph.parentBefore edge)
    Finset.univ.toList (fun v => Finset.mem_toList.mpr (Finset.mem_univ v)) trace

theorem supplied_intrinsic_iff_some_identify_success
    (experimentNodes : Experiment → List V) {target : Vertices V}
    (connected : District (ambient graph bidirected) target target) :
    IsSuppliedIntrinsic graph bidirected experimentNodes target ↔
      ∃ q, (∀ v, target v → v ∈ experimentNodes q) ∧ ∃ reductions ≤ Fintype.card V,
        Run (ambient graph bidirected) (fun v => v ∈ experimentNodes q) target true reductions := by
  constructor
  · rintro ⟨q, intrinsic⟩
    have included : ∀ v, target v → v ∈ experimentNodes q := intrinsic_subset_initial intrinsic
    obtain ⟨answer, reductions, trace, bound⟩ := identify_terminates included connected
    have yes := (ambient_identify_trace included connected trace).mpr intrinsic
    subst answer
    exact ⟨q, included, reductions, bound, trace⟩
  · rintro ⟨q, included, reductions, _, trace⟩
    exact ⟨q, (ambient_identify_trace included connected trace).mp rfl⟩

/-- Either an experiment omits a target variable or its eligible Identify
test reaches the rejecting fixed point. -/
def RejectsExperiment (G : Graph V) (source target : Vertices V) : Prop :=
  (∃ v, target v ∧ ¬ source v) ∨ ∃ reductions ≤ Fintype.card V, Run G source target false reductions

theorem unavailable_iff_all_experiments_reject
    (experimentNodes : Experiment → List V) {target : Vertices V}
    (connected : District (ambient graph bidirected) target target) :
    ¬ IsSuppliedIntrinsic graph bidirected experimentNodes target ↔
      ∀ q, RejectsExperiment (ambient graph bidirected) (fun v => v ∈ experimentNodes q) target := by
  constructor
  · intro unavailable q
    by_cases included : ∀ v, target v → v ∈ experimentNodes q
    · obtain ⟨answer, reductions, trace, bound⟩ := identify_terminates included connected
      cases answer
      · exact Or.inr ⟨reductions, bound, trace⟩
      · exact False.elim (unavailable ⟨q, (ambient_identify_trace included connected trace).mp rfl⟩)
    · exact Or.inl (Classical.byContradiction fun none => included fun v hv =>
        Classical.byContradiction fun missing => none ⟨v, hv, missing⟩)
  · rintro rejects ⟨q, intrinsic⟩
    have included : ∀ v, target v → v ∈ experimentNodes q := intrinsic_subset_initial intrinsic
    rcases rejects q with ⟨v, hv, missing⟩ | ⟨reductions, _, trace⟩
    · exact missing (included v hv)
    · have impossible := (ambient_identify_trace included connected trace).mpr intrinsic
      contradiction

#print axioms supplied_intrinsic_iff_some_identify_success
#print axioms unavailable_iff_all_experiments_reject

end CtfLean.IdentifySuppliedExperiments
