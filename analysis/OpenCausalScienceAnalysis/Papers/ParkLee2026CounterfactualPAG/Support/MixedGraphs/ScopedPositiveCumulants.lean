import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledFullKernel
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidencePAGRootAdapter

/-! The constructive Evidence moment theorem with its actual root
mechanism and root product law retained in the result. -/

namespace CtfLean.ScopedPositiveCumulants

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels CombinatorialCumulants EvidenceMixedMoments EvidenceCumulants
open EvidenceRootModel EvidenceOpenRealization FiniteProductLaw UniformCenteredBasis
open ControlledCumulantMap
open BowDownward LatentProjection CoveredActualObservationModels EvidencePAGRootAdapter
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)] [∀ v, DecidableEq (ResponseTable Value graph v)]

structure ScopedRealizer (diagram : Diagram V) where
  model : RealWeights.PositiveModel.{0, 0} Value graph (Spouses diagram)
  finite : Fintype model.State
  direct : FiniteDirectSCM Value ℝ diagram
  sameObservation : observedTable direct = observedMass model.mechanism.toModel model.law
  sameHardCell : ∀ retained row, hardCell direct retained row =
    kernelMass model.mechanism.toModel model.law retained row

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem atom_mass {A : Type} [Fintype A] (weight : A → ℝ) (point : A) :
    finiteMass weight (fun other => other = point) = weight point := by
  classical
  unfold finiteMass
  rw [Finset.sum_eq_single point]
  · exact ite_eq_left rfl
  · intro other _ distinct
    exact ite_eq_right distinct
  · intro missing
    exact (missing (Finset.mem_univ point)).elim

theorem open_scoped_uniform_cumulants (diagram : Diagram V) (reference : Valuation Value)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v)) :
    let B := Basis (graph := graph) reference
    let Key := Label (Connected (Spouses diagram)) B
    ∃ source : Set (Key → ℝ), IsOpen source ∧ (0 : Key → ℝ) ∈ source ∧
      ∀ target ∈ source, ∃ m : ScopedRealizer (Value := Value) (graph := graph) diagram,
        letI := m.finite
        HasCumulants (centeredMoment (Spouses diagram) m.model
          (fun v => UniformCenteredBasis.primal (fun _ => reference v))) (zeroExtend target) := by
  classical
  dsimp only
  let B := Basis (graph := graph) reference
  let Key := Label (Connected (Spouses diagram)) B
  let _ : ∀ v, Fintype (B v) := ControlledTau.rowBasisFintype reference
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  let base (v : V) : ResponseTable Value graph v := fun _ => reference v
  let defaults (v : V) : B v := Classical.choice (index_nonempty (base v) (two_response_tables atLeastTwo v))
  let edgeCount := Fintype.card (EdgeRoot (Spouses diagram) (Connected (Spouses diagram)) B)
  let edges : EdgeSignMoments.Edges V edgeCount := packedEndpoints (Spouses diagram)
  let tags : Fin edgeCount → Key := packedLabel (Spouses diagram)
  let pivot (key : Key) := Classical.choose (label_admissible key).1
  have pivot_in (key : Key) : pivot key ∈ vertices key := Classical.choose_spec (label_admissible key).1
  have fwd (e : Fin edgeCount) : Spouses diagram (edges e).1 (edges e).2 :=
    (packed_endpoint_scope (Spouses diagram) e).2.2.2
  have bwd (e : Fin edgeCount) : Spouses diagram (edges e).2 (edges e).1 := (fwd e).elim Or.inr Or.inl
  obtain ⟨box, opened, zeroIn, realize⟩ := open_box_of_positive_scms edges tags (Spouses diagram) fwd bwd
    vertices pivot pivot_in (fun _ => uniform) (fun v key => basisAt defaults key v)
    (fun v => dual (base v)) (fun v => uniform_positive (base v)) (fun v => uniform_total (base v))
    (fun v => dual_centered (base v))
  refine ⟨box, opened, zeroIn, ?_⟩
  intro target member
  obtain ⟨coefficient, zeroOutside, products, normalized, positive, _⟩ := realize target member
  let p := perturbedTables edges tags (fun _ => uniform) (fun v key => basisAt defaults key v)
    (fun v => dual (base v)) coefficient
  let m := positiveModel edges (Spouses diagram) fwd bwd p normalized positive
  let observed := finiteDirectModel diagram reference parents edges fwd p normalized positive
  let finite : Fintype m.State := (inferInstance : Fintype (State edges Value graph))
  let _ := finite
  refine ⟨⟨m, finite, observed,
    direct_observation_same_cells diagram reference parents edges fwd p normalized positive,
    direct_model_same_hard_cells diagram reference parents edges fwd p normalized positive⟩, ?_⟩
  constructor
  · intro requested
    have keyEmpty : ¬ Connected (Spouses diagram) (∅ : Finset V) :=
      fun h => Finset.not_nonempty_empty h.1
    simp only [zeroExtend, dite_eq_right keyEmpty]
  · intro active requested _
    rw [partitionMoment_zeroExtend]
    symm
    change centeredMoment (Spouses diagram) m (fun v => UniformCenteredBasis.primal (base v))
        active requested = partitionSum (Spouses diagram) target active requested
    rw [← centered_moment_eq_partition_sum (Spouses diagram) (fun _ => uniform) defaults
      (fun v => UniformCenteredBasis.primal (base v)) (fun v => dual (base v))
      (fun v => primal_centered (base v)) (fun v => dual_pairing (base v))
      coefficient zeroOutside target products active requested normalized]
    unfold centeredMoment
    apply Finset.sum_congr rfl
    intro trueState _
    congr 1
    change mass (EvidenceRootModel.law edges p normalized positive) (fun other => other = trueState) = _
    rw [EvidenceRootModel.law_mass]
    exact atom_mass (productWeight (rootWeight edges p)) trueState

#print axioms open_scoped_uniform_cumulants

end CtfLean.ScopedPositiveCumulants
