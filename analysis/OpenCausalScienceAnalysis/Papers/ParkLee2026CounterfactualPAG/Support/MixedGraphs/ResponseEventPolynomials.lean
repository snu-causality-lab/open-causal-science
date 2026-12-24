import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteObservableMoments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OpenControlledSCMs

/-! Probability of a predicate on the joint response tables as a polynomial
in the connected centered cumulants. -/

namespace CtfLean.ResponseEventPolynomials

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization FiniteEventSums
open CompleteMomentLabels CombinatorialCumulants PartitionContraction AffinePartitionMoments
open EvidenceMixedMoments FiniteObservableMoments OpenControlledSCMs KernelRowMoments
open scoped BigOperators

section MomentPolynomial

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Old New : V → Type} [∀ v, Fintype (Old v)]
variable {admissible : Finset V → Prop}

/-- Apply the partition moment formula to the polynomial coordinate variables,
including the singleton terms contributed by the constant basis function. -/
noncomputable def affineMomentPolynomial (coeff : ∀ v, New v → Option (Old v) → ℝ) :
    Family New (MvPolynomial (Label admissible Old) ℝ) :=
  partitionMoment (contract (withConstant (zeroExtend MvPolynomial.X))
    (fun v label opt => MvPolynomial.C (coeff v label opt)))

theorem eval_affineMomentPolynomial (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (theta : Label admissible Old → ℝ) (active : Finset V)
    (requested : (site : ↥active) → New site.val) :
    MvPolynomial.eval theta (affineMomentPolynomial coeff active requested) =
      partitionMoment (contract (withConstant (zeroExtend theta)) coeff) active requested := by
  classical
  unfold affineMomentPolynomial partitionMoment partProduct contract
  simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro part _
  apply Finset.prod_congr rfl
  intro block _
  apply Finset.sum_congr rfl
  intro choices _
  apply congrArg (fun x : ℝ => x * _)
  unfold withConstant zeroExtend
  split
  next all =>
    split
    · simp only [MvPolynomial.eval_X]
    · simp only [map_zero]
  next missing =>
    split
    · simp only [map_one]
    · simp only [map_zero]

end MomentPolynomial

/-- Exact finite-image decomposition of a preimage event into point events. -/
theorem mass_finite_image_as_atom_sum {State Target : Type} [Fintype Target] (law : FiniteLaw State ℝ)
    (responses : State → Target) (event : Target → Prop) :
    mass law (fun state => event (responses state)) =
      (by
        classical
        exact ∑ tables : Target,
          if event tables then mass law (fun state => responses state = tables) else 0) := by
  classical
  let piece (tables : Target) (state : State) :=
    responses state = tables ∧ event tables
  have covers (state : State) :
      event (responses state) ↔ ∃ tables ∈ Finset.univ.toList, piece tables state := by
    refine ⟨fun accepted => ⟨responses state,
      Finset.mem_toList.mpr (Finset.mem_univ _), rfl, accepted⟩, ?_⟩
    rintro ⟨_, _, eq, accepted⟩
    exact eq.symm ▸ accepted
  have unique (state : State) (left right : Target)
      (_ : left ∈ Finset.univ.toList) (_ : right ∈ Finset.univ.toList)
      (atLeft : piece left state) (atRight : piece right state) : left = right :=
    atLeft.1.symm.trans atRight.1
  rw [eventMass_eq_sum_of_disjoint law Finset.univ.toList _ piece
    (Finset.nodup_toList _) covers unique, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro tables _
  by_cases accepted : event tables
  · simp only [piece, accepted, and_true, ite_true]
  · simp only [piece, accepted, and_false, ite_false, mass_false]

section ResponseTables

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (reference : Valuation Value)

local notation "TableBasis" => ControlledCumulantMap.Basis (graph := graph) reference
local notation "Coordinate" => Label (Connected bidirected) TableBasis

/-- Affine centered-basis coefficients of the indicator for one response table. -/
noncomputable def tableCoefficient (v : V) (target : ResponseTable Value graph v) :
    Option (TableBasis v) → ℝ
  | none => LocalResponseTables.expectation UniformCenteredBasis.uniform
      (UniformCenteredBasis.indicator target)
  | some index => UniformCenteredBasis.indicator target index.val -
      UniformCenteredBasis.indicator target (fun _ => reference v)

omit [Fintype V] [DecidableEq V] in
theorem table_indicator_affine {State : Type} (model : Model Value State graph)
    (v : V) (target : ResponseTable Value graph v) (state : State) :
    (∑ opt : Option (TableBasis v), tableCoefficient reference v target opt *
      addConstant
        (fun v index state => UniformCenteredBasis.primal (fun _ => reference v) index
          (responseState model state v))
        v opt state) = UniformCenteredBasis.indicator target (responseState model state v) := by
  rw [Fintype.sum_option]
  simp only [tableCoefficient, addConstant, mul_one]
  exact (UniformCenteredBasis.observable_expansion (fun _ => reference v)
    (UniformCenteredBasis.indicator target) (responseState model state v)).symm

omit [DecidableEq V] [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem table_indicator_product {State : Type} (model : Model Value State graph)
    (target : ResponseState Value graph) (state : State) :
    (∏ v : ↥(Finset.univ : Finset V),
      UniformCenteredBasis.indicator (target v.val) (responseState model state v.val) : ℝ) =
      (by classical exact if responseState model state = target then 1 else 0) := by
  classical
  split
  next same =>
    apply Finset.prod_eq_one
    intro v _
    exact ite_eq_left (congrFun same v.val)
  next different =>
    obtain ⟨v, mismatch⟩ : ∃ v, responseState model state v ≠ target v := by
      by_contra none
      apply different
      funext v
      by_contra unequal
      exact none ⟨v, unequal⟩
    exact Finset.prod_eq_zero (i := ⟨v, Finset.mem_univ v⟩)
      (Finset.mem_univ _) (ite_eq_right mismatch)

omit [DecidableEq V] [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem response_atom_mass_eq_moment {State : Type} [Fintype State]
    (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (target : ResponseState Value graph) :
    mass law (fun state => responseState model state = target) =
      atomMoment law
        (fun v table state => UniformCenteredBasis.indicator table
          (responseState model state v))
        Finset.univ (fun v => target v.val) := by
  classical
  rw [event_mass_as_atom_sum]
  unfold atomMoment
  apply Finset.sum_congr rfl
  intro state _
  rw [table_indicator_product]
  by_cases same : responseState model state = target
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same]

/-- Sum the polynomial point probabilities of exactly the accepted response
tuples. The polynomial depends on the predicate and the reference table basis. -/
noncomputable def eventPolynomial (bidirected : V → V → Prop)
    (event : ResponseState Value graph → Prop) :
    MvPolynomial (Label (Connected bidirected) TableBasis) ℝ := by
  classical
  exact ∑ tables : ResponseState Value graph,
    if event tables then affineMomentPolynomial (tableCoefficient reference)
      Finset.univ (fun v => tables v.val) else 0

theorem event_mass_eq_eval_of_connected_moments {State : Type} [Fintype State]
    (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (theta : Coordinate → ℝ)
    (has : HasCumulants
      (atomMoment law (fun v index state => UniformCenteredBasis.primal (fun _ => reference v)
        index (responseState model state v)))
      (zeroExtend theta))
    (event : ResponseState Value graph → Prop) :
    mass law (fun state => event (responseState model state)) =
      MvPolynomial.eval theta (eventPolynomial reference bidirected event) := by
  classical
  rw [mass_finite_image_as_atom_sum]
  unfold eventPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro tables _
  by_cases accepted : event tables
  · simp only [ite_eq_left accepted, eval_affineMomentPolynomial]
    rw [response_atom_mass_eq_moment]
    let observable (v : V) (index : TableBasis v) (state : State) : ℝ :=
      UniformCenteredBasis.primal (fun _ => reference v) index
        (responseState model state v)
    have moments : HasCumulants (atomMoment law observable) (zeroExtend theta) := has
    rw [← atomMoment_affine law observable (zeroExtend theta) moments
      (tableCoefficient reference)]
    congr 1
    funext v table state
    exact (table_indicator_affine reference model v table state).symm
  · simp only [ite_eq_right accepted, map_zero]

theorem event_mass_eq_eval
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : Coordinate → ℝ)
    (has : HasCumulants
      (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      (zeroExtend theta))
    (event : ResponseState Value graph → Prop) :
    mass m.law (fun state => event (responseState m.mechanism.toModel state)) =
      MvPolynomial.eval theta (eventPolynomial reference bidirected event) :=
  event_mass_eq_eval_of_connected_moments reference m.mechanism.toModel m.law theta has event

/-- Evaluate at the actual connected cumulants extracted from the model. -/
theorem event_mass_eq_eval_connected_cumulants
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : Coordinate → ℝ)
    (has : HasCumulants
      (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      (zeroExtend theta))
    (event : ResponseState Value graph → Prop) :
    mass m.law (fun state => event (responseState m.mechanism.toModel state)) =
      MvPolynomial.eval (connectedCumulants bidirected reference m)
        (eventPolynomial reference bidirected event) := by
  have equality : connectedCumulants bidirected reference m = theta := by
    funext label
    unfold connectedCumulants
    rw [cumulants_eq_of_partition_moments has]
    simp only [zeroExtend, dite_eq_left label.1.property]
  rw [equality]
  exact event_mass_eq_eval reference m theta has event

end ResponseTables

#print axioms eval_affineMomentPolynomial
#print axioms mass_finite_image_as_atom_sum
#print axioms event_mass_eq_eval_of_connected_moments
#print axioms event_mass_eq_eval
#print axioms event_mass_eq_eval_connected_cumulants

end CtfLean.ResponseEventPolynomials
