import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceMixedMoments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteEventSums

/-! An ordinary interventional kernel is a joint row-indicator moment
under the actual finite SCM law. -/

namespace CtfLean.KernelRowMoments

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open FiniteEventSums
open scoped BigOperators

variable {State : Type*} [Fintype State]

theorem event_mass_as_atom_sum (law : FiniteLaw State ℝ) (event : State → Prop) :
    mass law event =
      (by
        classical
        exact ∑ state, mass law (fun other => other = state) *
          if event state then 1 else 0) := by
  classical
  let piece (point state : State) := state = point ∧ event state
  have covers (state : State) : event state ↔ ∃ point ∈ Finset.univ.toList, piece point state := by
    refine ⟨fun h => ⟨state, Finset.mem_toList.mpr (Finset.mem_univ _), rfl, h⟩, ?_⟩
    rintro ⟨_, _, _, h⟩
    exact h
  have unique (state left right : State) (_ : left ∈ Finset.univ.toList)
      (_ : right ∈ Finset.univ.toList) (leftHolds : piece left state)
      (rightHolds : piece right state) : left = right :=
    leftHolds.1.symm.trans rightHolds.1
  rw [eventMass_eq_sum_of_disjoint law Finset.univ.toList event piece
    (Finset.nodup_toList _) covers unique, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro point _
  by_cases included : event point
  · simp only [ite_eq_left included, mul_one]
    apply congrArg (mass law)
    funext other
    exact propext ⟨And.left, fun exactPoint => ⟨exactPoint, exactPoint.symm ▸ included⟩⟩
  · simp only [ite_eq_right included, mul_zero]
    rw [← mass_false law]
    apply congrArg (mass law)
    funext other
    exact propext ⟨fun h => included (h.1 ▸ h.2), False.elim⟩

variable {Vertex : Type*} {Value : Vertex → Type*} {graph : Graph Vertex}

noncomputable def rowIndicator (model : Model Value State graph) (row : Valuation Value)
    (vertex : Vertex) (state : State) : ℝ := by
  classical
  exact if model.mechanism vertex state (fun p _ => row p) = row vertex then 1 else 0

omit [Fintype State] in
theorem joint_row_indicator (model : Model Value State graph) (row : Valuation Value)
    (retained : Finset Vertex) (state : State) :
    (∏ vertex : ↥retained, rowIndicator model row vertex.val state) =
      (by
        classical
        exact if ∀ vertex ∈ retained, model.mechanism vertex state (fun p _ => row p) = row vertex
          then 1 else 0) := by
  classical
  split
  next simultaneous =>
    refine Finset.prod_eq_one ?_
    intro vertex _
    exact ite_eq_left (simultaneous vertex.val vertex.property)
  next notSimultaneous =>
    obtain ⟨vertex, member, different⟩ :
        ∃ vertex ∈ retained, model.mechanism vertex state (fun p _ => row p) ≠ row vertex := by
      by_contra h
      apply notSimultaneous
      intro vertex member
      by_contra noMatch
      exact h ⟨vertex, member, noMatch⟩
    exact Finset.prod_eq_zero (i := ⟨vertex, member⟩) (Finset.mem_univ _) (ite_eq_right different)

/-- The actual (Q[S]) cell is the expectation of the product of its
selected mechanism-row indicators. -/
theorem kernel_eq_joint_row_moment (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (retained : Finset Vertex) (row : Valuation Value) :
    kernelMass model law (fun v => v ∈ retained) row =
      ∑ state, mass law (fun other => other = state) *
        ∏ vertex : ↥retained, rowIndicator model row vertex.val state := by
  classical
  let rows := fun state => ∀ v ∈ retained, model.mechanism v state (fun p _ => row p) = row v
  have kernel_event : kernelMass model law (fun v => v ∈ retained) row = mass law rows := by
    unfold kernelMass mass
    exact @eventMass_eq_of_equivalence State ℝ _ _ _ _ law _ _
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
      (fun state => @kernel_event_iff_parent_constraints Vertex Value State graph model state
        (fun v => v ∈ retained) (fun _ => Classical.propDecidable _) row)
  rw [kernel_event, event_mass_as_atom_sum law rows]
  apply Finset.sum_congr rfl
  intro state _
  rw [joint_row_indicator model row retained state]
  by_cases realized : ∀ vertex ∈ retained,
      model.mechanism vertex state (fun p _ => row p) = row vertex
  · simp only [rows, ite_eq_left realized]
  · simp only [rows, ite_eq_right realized]

#print axioms event_mass_as_atom_sum
#print axioms kernel_eq_joint_row_moment

end CtfLean.KernelRowMoments
