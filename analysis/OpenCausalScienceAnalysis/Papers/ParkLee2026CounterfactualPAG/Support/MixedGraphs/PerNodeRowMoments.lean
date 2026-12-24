import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceTauRealization

/-! A selected assignment can use a different complete parent context
at each mechanism. Its probability is the same affine partition sum
used for ordinary kernels, with those contexts supplied separately. -/

namespace CtfLean.PerNodeRowMoments

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization KernelRowMoments
open CombinatorialCumulants CompleteMomentLabels ControlledCumulantMap ControlledTau
open PartitionContraction AffinePartitionMoments FiniteObservableMoments
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {State : Type} [Fintype State]

noncomputable def coefficients (reference : Valuation Value) (profiles : V → Valuation Value) :
    ∀ v : V, Unit → Option (Basis (graph := graph) reference v) → ℝ :=
  fun v => rowCoefficients reference (profiles v) v

noncomputable def centeredObservable (reference : Valuation Value)
    (model : Model Value State graph) :
    ∀ v, Basis (graph := graph) reference v → State → ℝ := by
  classical
  exact fun v i state => UniformCenteredBasis.primal (fun _ => reference v) i
    (responseState model state v)

/-- Mass of the conjunction of one specified response-table cell per site. -/
theorem selected_rows_eq_affine_partition
    (reference : Valuation Value) (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (profiles : V → Valuation Value) (active : Finset V)
    (family : Family (Basis (graph := graph) reference) ℝ)
    (moments : HasCumulants (atomMoment law (centeredObservable reference model)) family) :
    mass law (fun state => ∀ v : ↥active,
      model.mechanism v.val state (fun p _ => profiles v.val p) = profiles v.val v.val) =
      partitionMoment (contract (withConstant family)
        (coefficients (graph := graph) reference profiles)) active (fun _ => ()) := by
  classical
  rw [← atomMoment_affine law (centeredObservable reference model) family moments,
    event_mass_as_atom_sum]
  unfold atomMoment
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  have localIndicator (v : V) :
      (∑ pick : Option (Basis (graph := graph) reference v),
        coefficients reference profiles v () pick *
          addConstant (centeredObservable reference model) v pick state) =
      (if model.mechanism v state (fun p _ => profiles v p) = profiles v v then 1 else 0 : ℝ) := by
    have expansion := row_indicator_affine_sum (graph := graph) reference (profiles v) v
      (responseState model state v)
    calc
      _ = ∑ pick : Option (Basis (graph := graph) reference v),
          rowCoefficients reference (profiles v) v () pick *
            pick.elim 1 (fun i => UniformCenteredBasis.primal (fun _ => reference v) i
              (responseState model state v)) := by
        apply Finset.sum_congr rfl
        intro pick _
        cases pick <;> rfl
      _ = _ := by
        rw [← expansion]
        unfold indicator responseState rowAt
        rfl
  simp_rw [localIndicator]
  by_cases holds : ∀ v : ↥active,
      model.mechanism v.val state (fun p _ => profiles v.val p) = profiles v.val v.val
  · rw [ite_eq_left holds]
    symm
    exact Finset.prod_eq_one (fun v _ => ite_eq_left (holds v))
  · rw [ite_eq_right holds]
    symm
    push Not at holds
    obtain ⟨v, unsatisfied⟩ := holds
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right unsatisfied)

#print axioms selected_rows_eq_affine_partition

end CtfLean.PerNodeRowMoments
