import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelFactorization

/-! Disjoint exhaustive finite event decompositions for the weighted SCM law. -/

namespace CtfLean.FiniteEventSums

open KernelSemantics KernelFactorization FiniteExogenous
open Lean.Grind

universe u v w
variable {State : Type u} {Index : Type v} {Scalar : Type}

theorem mass_false [AddCommMonoid Scalar] [One Scalar] [LE Scalar]
    (law : FiniteLaw State Scalar) : mass law (fun _ => False) = 0 := by
  classical
  unfold mass eventMass
  induction law.rows with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨state, weight⟩
    rw [rowMass, ite_eq_right (fun h => h), ih, AddCommMonoid.add_zero]

theorem mass_disjoint_union [AddCommMonoid Scalar] [One Scalar] [LE Scalar]
    (law : FiniteLaw State Scalar) (left right : State → Prop)
    (separate : ∀ s, left s → ¬ right s) :
    mass law (fun s => left s ∨ right s) = mass law left + mass law right := by
  classical
  unfold mass eventMass
  induction law.rows with
  | nil => exact (AddCommMonoid.add_zero _).symm
  | cons entry rest ih =>
    rcases entry with ⟨state, weight⟩
    simp only [rowMass, ih]
    by_cases hL : left state
    · simp only [ite_eq_left (Or.inl hL), ite_eq_left hL, ite_eq_right (separate state hL),
        AddCommMonoid.zero_add, AddCommMonoid.add_assoc]
    · by_cases hR : right state
      · simp only [ite_eq_left (Or.inr hR), ite_eq_right hL, ite_eq_left hR, AddCommMonoid.zero_add,
          AddCommMonoid.add_left_comm]
      · have neither : ¬ (left state ∨ right state) := fun h => h.elim hL hR
        simp only [ite_eq_right neither, ite_eq_right hL, ite_eq_right hR, AddCommMonoid.zero_add]

/-- The weighted finite SCM law as a finitely additive probability. -/
noncomputable def finiteProbability [Semiring Scalar] [LE Scalar] [Std.IsPreorder Scalar]
    [OrderedAdd Scalar] (law : FiniteLaw State Scalar) :
    FinitelyAdditiveProbability State Scalar where
  mass := mass law
  empty := mass_false law
  total := by
    unfold mass eventMass
    rw [show (fun _ : State => Classical.propDecidable True) =
        (fun _ : State => (inferInstance : Decidable True)) from Subsingleton.elim _ _]
    exact law.normalized
  nonnegative event := by
    have le : mass law (fun _ => False) ≤ mass law event :=
      @eventMass_le_of_implication State Scalar _ _ _ _ law _ _ (fun _ => Classical.propDecidable _)
        (fun _ => Classical.propDecidable _) (fun _ h => h.elim)
    rwa [mass_false] at le
  add_union left right disjoint :=
    mass_disjoint_union law left right (fun state hl hr => disjoint state ⟨hl, hr⟩)

/-- A finite disjoint sum applies to any scalar type with addition and zero. -/
theorem probability_eq_sum_of_disjoint {Weight : Type w} [Add Weight] [Zero Weight]
    [One Weight] [LE Weight] (law : FinitelyAdditiveProbability State Weight) (choices : List Index)
    (whole : State → Prop) (piece : Index → State → Prop) (nodup : choices.Nodup)
    (covered : ∀ s, whole s ↔ ∃ i ∈ choices, piece i s)
    (unique : ∀ s i j, i ∈ choices → j ∈ choices → piece i s → piece j s → i = j) :
    law.mass whole = (choices.map (fun i => law.mass (piece i))).sum := by
  rw [show whole = (fun s => ∃ i ∈ choices, piece i s) from funext (fun s => propext (covered s))]
  clear whole covered
  induction choices with
  | nil =>
    have empty : (fun s => ∃ i ∈ ([] : List Index), piece i s) = fun _ => False := by
      funext s
      simp
    rw [empty, law.empty]
    rfl
  | cons i rest ih =>
    obtain ⟨notInTail, tailNodup⟩ := List.nodup_cons.mp nodup
    have firstOrRest : (fun s => ∃ j ∈ i :: rest, piece j s) =
        (fun s => piece i s ∨ ∃ j ∈ rest, piece j s) := by
      funext s
      apply propext
      constructor
      · rintro ⟨j, hj, hPiece⟩
        rcases List.mem_cons.mp hj with same | later
        · exact Or.inl (same ▸ hPiece)
        · exact Or.inr ⟨j, later, hPiece⟩
      · rintro (here | ⟨j, hj, later⟩)
        · exact ⟨i, List.mem_cons_self, here⟩
        · exact ⟨j, List.mem_cons_of_mem _ hj, later⟩
    have separate : ∀ s, piece i s → ¬ (∃ j ∈ rest, piece j s) := by
      rintro s hi ⟨j, hj, hPiece⟩
      have same := unique s i j List.mem_cons_self (List.mem_cons_of_mem _ hj) hi hPiece
      exact notInTail (same.symm ▸ hj)
    have uniqueTail (s : State) (j k : Index) (hj : j ∈ rest) (hk : k ∈ rest) :
        piece j s → piece k s → j = k :=
      unique s j k (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ hk)
    rw [firstOrRest, law.add_union _ _ (fun state h => separate state h.1 h.2), ih tailNodup uniqueTail]
    rfl

theorem eventMass_eq_sum_of_disjoint [Semiring Scalar] [LE Scalar] [Std.IsPreorder Scalar]
    [OrderedAdd Scalar] (law : FiniteLaw State Scalar) (choices : List Index)
    (whole : State → Prop) (piece : Index → State → Prop) (nodup : choices.Nodup)
    (covered : ∀ s, whole s ↔ ∃ i ∈ choices, piece i s)
    (unique : ∀ s i j, i ∈ choices → j ∈ choices → piece i s → piece j s → i = j) :
    mass law whole = (choices.map (fun i => mass law (piece i))).sum :=
  probability_eq_sum_of_disjoint (finiteProbability law) choices whole piece nodup covered unique

#print axioms probability_eq_sum_of_disjoint
#print axioms eventMass_eq_sum_of_disjoint

end CtfLean.FiniteEventSums
