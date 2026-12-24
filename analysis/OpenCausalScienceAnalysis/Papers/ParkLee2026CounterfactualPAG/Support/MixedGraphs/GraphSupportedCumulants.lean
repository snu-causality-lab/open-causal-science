import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteObservableIndependence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DisconnectedCumulants

/-! Every compatible finite SCM has cumulants supported on connected blocks.
-/

namespace CtfLean.GraphSupportedCumulants

open WorldTerms FiniteExogenous CombinatorialCumulants CompleteMomentLabels
open EvidenceMixedMoments FiniteObservableIndependence DisconnectedCumulants

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value BasisIndex : V → Type} {graph : Graph V} {bidirected : V → V → Prop}

theorem centered_cumulant_zero_of_disconnected
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (observable : ∀ v, BasisIndex v → ResponseTable Value graph v → ℝ)
    (active : Finset V) (requested : (v : ↥active) → BasisIndex v.val)
    (notConnected : ¬ Connected bidirected active) :
    cumulants (centeredMoment bidirected m observable) active requested = 0 := by
  classical
  by_cases nonempty : active.Nonempty
  · obtain ⟨left, right, leftNonempty, rightNonempty, covers, separated⟩ :=
      nonadjacent_split_of_disconnected active nonempty notConnected
    have leftIn : left ⊆ active := covers ▸ Finset.subset_union_left
    have rightIn : right ⊆ active := covers ▸ Finset.subset_union_right
    have activeLeft : (active ∩ left).Nonempty := by
      obtain ⟨v, hv⟩ := leftNonempty
      exact ⟨v, Finset.mem_inter.mpr ⟨leftIn hv, hv⟩⟩
    have activeRight : (active \ left).Nonempty := by
      obtain ⟨v, hv⟩ := rightNonempty
      exact ⟨v, Finset.mem_sdiff.mpr ⟨rightIn hv, fun vl => separated.1 v vl hv⟩⟩
    apply cumulant_zero_of_split_moments _ active left requested activeLeft activeRight
    intro S subset req _ _
    have separateParts : Nonadjacent bidirected
        (fun v => v ∈ S ∩ left) (fun v => v ∈ S \ left) := by
      refine ⟨?_, ?_⟩
      · intro v inBoth inRight
        exact (Finset.mem_sdiff.mp inRight).2 (Finset.mem_inter.mp inBoth).2
      · intro v w inLeft inRight
        obtain ⟨wS, notLeft⟩ := Finset.mem_sdiff.mp inRight
        have wInRight : w ∈ right := by
          have atActive := subset wS
          rw [← covers] at atActive
          exact (Finset.mem_union.mp atActive).resolve_left notLeft
        exact separated.2 v w (Finset.mem_inter.mp inLeft).2 wInRight
    have same : (S ∩ left) ∪ (S \ left) = S := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases retained : v ∈ left
        · exact Or.inl ⟨h, retained⟩
        · exact Or.inr ⟨h, retained⟩
    exact centeredMoment_split_nonadjacent m observable _ _ S same separateParts req
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp nonempty
    exact (cumulants_spec (centeredMoment bidirected m observable)).1 requested

theorem centered_cumulants_zeroExtend
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (observable : ∀ v, BasisIndex v → ResponseTable Value graph v → ℝ) :
    cumulants (centeredMoment bidirected m observable) =
      zeroExtend (fun label : Label (Connected bidirected) BasisIndex =>
        cumulants (centeredMoment bidirected m observable) label.1.val label.2) := by
  classical
  funext active requested
  by_cases admissible : Connected bidirected active
  · simp only [zeroExtend, dite_eq_left admissible]
  · rw [centered_cumulant_zero_of_disconnected m observable active requested admissible]
    simp only [zeroExtend, dite_eq_right admissible]

#print axioms centered_cumulant_zero_of_disconnected
#print axioms centered_cumulants_zeroExtend

end CtfLean.GraphSupportedCumulants
