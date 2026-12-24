import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalControlledCoordinates
import Mathlib.Algebra.Module.LinearMap.Basic

/-! A continuous real right inverse for the controlled cumulant map
whose values at rational inputs are rational. -/

namespace CtfLean.ControlledTau

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap
open RationalWitnessWeights
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {admissible : Finset V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]

local notation "Theta" ref => Label admissible (Basis (graph := graph) ref)
local notation "Cells" ref => Key (admissible := admissible) (graph := graph) ref

noncomputable def controlledLinear (reference : Valuation Value) :
    ((Theta reference) → ℝ) →ₗ[ℝ] ((Cells reference) → ℝ) where
  toFun theta i := coordinateMap reference theta i.1 i.2
  map_add' first second := by
    funext i
    simp only [coordinateMap, blockMap, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' rate theta := by
    funext i
    simp only [coordinateMap, blockMap, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum]

theorem exists_continuous_rational_section (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a) :
    ∃ lift : ((Cells reference) → ℝ) → ((Theta reference) → ℝ),
      Continuous lift ∧ lift 0 = 0 ∧
      (∀ cells, controlledLinear reference (lift cells) = cells) ∧
      (∀ cells, (∀ i, IsRational (cells i)) → ∀ label, IsRational (lift cells label)) := by
  classical
  let select (i j : Cells reference) : ℚ := if j = i then 1 else 0
  let rationalBasis (i : Cells reference) : (Theta reference) → ℚ :=
    Classical.choose (rational_controlled_corners reference different (select i))
  have readsBasis (i j : Cells reference) :
      controlledLinear reference (fun label => (rationalBasis i label : ℝ)) j =
        (select i j : ℝ) :=
    Classical.choose_spec (rational_controlled_corners reference different (select i)) j
  let lift (cells : (Cells reference) → ℝ) (label : Theta reference) : ℝ :=
    ∑ i, cells i * (rationalBasis i label : ℝ)
  refine ⟨lift, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro label
    unfold lift
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).mul continuous_const
  · funext label
    simp [lift]
  · intro cells
    have expanded : lift cells =
        ∑ i : Cells reference, cells i • (fun label => (rationalBasis i label : ℝ)) := by
      funext label
      simp [lift, Finset.sum_apply]
    rw [expanded, map_sum]
    funext j
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, readsBasis]
    rw [Finset.sum_eq_single j]
    · simp [select]
    · intro i _ different
      simp [select, Ne.symm different]
    · exact fun absent => (absent (Finset.mem_univ j)).elim
  · intro cells rational label
    exact finset_sum_isRational _ _ (fun i _ => (rational i).mul (isRational_rat (rationalBasis i label)))

#print axioms exists_continuous_rational_section

end CtfLean.ControlledTau
