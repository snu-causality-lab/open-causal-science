import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledTau
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformRowIndicator
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PartitionAffineContraction
import Mathlib.Data.Fintype.BigOperators

/-! The row-indicator partition formula obtained by contracting centered
response cumulants and adjoining the singleton uniform means. -/

namespace CtfLean.ControlledTau

open WorldTerms FiniteExogenous CompleteMomentLabels CompleteMomentExpansion
open ControlledCumulantMap CombinatorialCumulants
open PartitionContraction AffinePartitionMoments PartitionAffineContraction
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {admissible : Finset V → Prop}

noncomputable instance rowBasisFintype (reference : Valuation Value) (v : V) :
    Fintype (Basis (graph := graph) reference v) := by
  classical
  unfold Basis Index UniformCenteredBasis.Index
  infer_instance

noncomputable def rowCoefficients (reference row : Valuation Value) :
    ∀ v : V, Unit → Option (Basis (graph := graph) reference v) → ℝ :=
  fun v _ pick => pick.elim (1 / (Fintype.card (Value v) : ℝ))
    (rowCoefficient (reference v) (rowAt (graph := graph) row v) (row v))

/-- The only uncentering term is the mean on a singleton block. -/
noncomputable def singletonBaseline (B : Block admissible) : ℝ :=
  if B.val.card = 1 then ∏ v : ↥B.val, (1 : ℝ) / (Fintype.card (Value v.val) : ℝ) else 0

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)] in
theorem singleton_connected (bidirected : V → V → Prop) (v : V) :
    Connected bidirected ({v} : Finset V) := by
  refine ⟨⟨v, Finset.mem_singleton_self _⟩, ?_⟩
  intro x y hx hy
  have he : y = x := (Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hx).symm
  subst y
  exact .stay

theorem row_indicator_affine_sum (reference row : Valuation Value) (v : V)
    (table : ResponseTable Value graph v) :
    (indicator (row v) (table (rowAt (graph := graph) row v)) : ℝ) =
      (by classical exact
        ∑ pick : Option (Basis (graph := graph) reference v),
          rowCoefficients reference row v () pick *
            pick.elim 1 (fun idx => UniformCenteredBasis.primal (fun _ => reference v) idx table)) := by
  classical
  rw [Fintype.sum_option]
  simp only [rowCoefficients, Option.elim_none, Option.elim_some, mul_one]
  rw [row_indicator_expansion (reference v) (rowAt (graph := graph) row v) (row v) table,
    uniform_row_indicator_mean]

noncomputable def rowCumulantLabels (reference row : Valuation Value)
    (theta : Label admissible (Basis (graph := graph) reference) → ℝ) :
    Label admissible (fun _ : V => Unit) → ℝ :=
  fun label => blockMap reference label.1.val (fun i => theta ⟨label.1, i⟩) row +
    singletonBaseline (Value := Value) label.1

theorem contract_zeroExtend_rows (reference row : Valuation Value)
    (singletons : ∀ v : V, admissible {v})
    (theta : Label admissible (Basis (graph := graph) reference) → ℝ) :
    contract (withConstant (zeroExtend theta)) (rowCoefficients reference row) =
      zeroExtend (rowCumulantLabels reference row theta) := by
  classical
  funext active selected
  rw [contract_withConstant]
  by_cases connected : admissible active
  · simp only [zeroExtend, dite_eq_left connected, rowCumulantLabels, singletonBaseline,
      blockMap, contract, rowCoefficients, Option.elim_none, Option.elim_some]
  · have noSingleton : active.card ≠ 1 := by
      intro one
      obtain ⟨v, equal⟩ := Finset.card_eq_one.mp one
      exact connected (equal.symm ▸ singletons v)
    simp only [zeroExtend, dite_eq_right connected, contract, zero_mul, Finset.sum_const_zero,
      ite_eq_right noSingleton, add_zero]

theorem jointCoordinate_eq_partition_of_row_coefficients (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (singletons : ∀ v : V, admissible {v})
    (theta : Label admissible (Basis (graph := graph) reference) → ℝ)
    (i : Key (admissible := admissible) (graph := graph) reference) :
    jointCoordinate reference different (singletonBaseline (Value := Value)) theta i =
      partitionMoment
        (contract (withConstant (zeroExtend theta))
          (rowCoefficients reference (cornerValuation reference i.1.val i.2)))
        i.1.val (fun _ => ()) := by
  classical
  rw [jointCoordinate_partition_expansion, contract_zeroExtend_rows _ _ singletons,
    partitionMoment_zeroExtend]
  apply Finset.sum_congr rfl
  intro part _
  apply Finset.prod_congr rfl
  intro piece _
  rfl

#print axioms singleton_connected
#print axioms row_indicator_affine_sum
#print axioms contract_zeroExtend_rows
#print axioms jointCoordinate_eq_partition_of_row_coefficients

end CtfLean.ControlledTau
