import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.WorldTerms

/-! A common requested value for each variable in a finite list of world atoms. -/
namespace CtfLean.PAGOneValueFeasibility

open WorldTerms

variable {V : Type} {Value : V → Type}

def OneValue {n : Nat} (atoms : List (WorldAtom Value n)) : Prop :=
  ∀ a ∈ atoms, ∀ b ∈ atoms, ∀ h : a.var = b.var, h ▸ a.value = b.value

theorem common_row {n : Nat} (fallback : Valuation Value)
    (atoms : List (WorldAtom Value n)) (one : OneValue atoms) :
    ∃ row : Valuation Value, ∀ a ∈ atoms, row a.var = a.value := by
  classical
  let occurring (v : V) := ∃ a ∈ atoms, a.var = v
  let row : Valuation Value := fun v =>
    if seen : occurring v then
      (Classical.choose_spec seen).2 ▸ (Classical.choose seen).value
    else fallback v
  refine ⟨row,?_⟩
  intro a member
  have seen : occurring a.var := ⟨a,member,rfl⟩
  unfold row
  rw [dite_eq_left seen]
  exact one (Classical.choose seen) (Classical.choose_spec seen).1 a member
    (Classical.choose_spec seen).2

end CtfLean.PAGOneValueFeasibility
