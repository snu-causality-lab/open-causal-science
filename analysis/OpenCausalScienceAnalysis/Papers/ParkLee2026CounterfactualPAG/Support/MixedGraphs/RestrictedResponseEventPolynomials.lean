import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ResponseEventPolynomials

/-! A predicate on selected response functions has the partition polynomial
of that marginal. Open cumulant realization identifies it with the full
response polynomial of the lifted predicate. -/

namespace CtfLean.RestrictedResponseEventPolynomials

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels CombinatorialCumulants EvidenceCumulants EvidenceMixedMoments
open FiniteObservableMoments ResponseEventPolynomials KernelRowMoments
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (reference : Valuation Value)

local notation "TableBasis" => ControlledCumulantMap.Basis (graph := graph) reference
local notation "Coordinate" => Label (Connected bidirected) TableBasis

abbrev ResponseSubtuple (Value : V → Type) (graph : Graph V) (active : Finset V) :=
  (v : ↥active) → ResponseTable Value graph v.val

def restrictTables (active : Finset V) (tables : ResponseState Value graph) :
    ResponseSubtuple Value graph active := fun v => tables v.val

/-- The accepted response tuples on `active` sum joint indicator moments
whose partition blocks are contained in `active`. -/
noncomputable def restrictedEventPolynomial (bidirected : V → V → Prop)
    (active : Finset V) (event : ResponseSubtuple Value graph active → Prop) :
    MvPolynomial (Label (Connected bidirected) TableBasis) ℝ := by
  classical
  exact ∑ tables : ResponseSubtuple Value graph active,
    if event tables then affineMomentPolynomial (tableCoefficient reference) active tables else 0

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem joint_indicators {State : Type} (model : Model Value State graph) (state : State)
    (active : Finset V) (tables : ResponseSubtuple Value graph active) :
    (∏ v : ↥active, UniformCenteredBasis.indicator (tables v) (responseState model state v.val) : ℝ) =
      (by classical exact if restrictTables active (responseState model state) = tables then 1 else 0) := by
  classical
  by_cases same : restrictTables active (responseState model state) = tables
  · rw [ite_eq_left same]
    exact Finset.prod_eq_one (fun v _ => ite_eq_left (congrFun same v))
  · rw [ite_eq_right same]
    obtain ⟨v, mismatch⟩ : ∃ v : ↥active, responseState model state v.val ≠ tables v := by
      by_contra all
      apply same
      funext v
      by_contra unequal
      exact all ⟨v, unequal⟩
    exact Finset.prod_eq_zero (i := v) (Finset.mem_univ _) (ite_eq_right mismatch)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem restricted_atom_mass_eq_moment {State : Type} [Fintype State]
    (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (active : Finset V) (tables : ResponseSubtuple Value graph active) :
    mass law (fun state => restrictTables active (responseState model state) = tables) =
      atomMoment law
        (fun v table state => UniformCenteredBasis.indicator table (responseState model state v))
        active tables := by
  classical
  rw [event_mass_as_atom_sum]
  unfold atomMoment
  apply Finset.sum_congr rfl
  intro state _
  rw [joint_indicators]
  by_cases same : restrictTables active (responseState model state) = tables
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same]

theorem restricted_event_mass_eq_eval {State : Type} [Fintype State]
    (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (theta : Coordinate → ℝ)
    (has : HasCumulants
      (atomMoment law (fun v index state => UniformCenteredBasis.primal (fun _ => reference v)
        index (responseState model state v)))
      (zeroExtend theta))
    (active : Finset V) (event : ResponseSubtuple Value graph active → Prop) :
    mass law (fun state => event (restrictTables active (responseState model state))) =
      MvPolynomial.eval theta (restrictedEventPolynomial reference bidirected active event) := by
  classical
  rw [mass_finite_image_as_atom_sum]
  unfold restrictedEventPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro tables _
  by_cases accepted : event tables
  · simp only [ite_eq_left accepted, eval_affineMomentPolynomial]
    rw [restricted_atom_mass_eq_moment]
    let observable (v : V) (index : TableBasis v) (state : State) : ℝ :=
      UniformCenteredBasis.primal (fun _ => reference v) index (responseState model state v)
    have moments : HasCumulants (atomMoment law observable) (zeroExtend theta) := has
    rw [← atomMoment_affine law observable (zeroExtend theta) moments (tableCoefficient reference)]
    congr 1
    funext v table state
    exact (table_indicator_affine reference model v table state).symm
  · simp only [ite_eq_right accepted, map_zero]

variable [∀ v, Fintype (Value v)]

/-- At finite nontrivial domains, the full event polynomial of the lifted
predicate equals its marginal polynomial as a formal identity. -/
theorem eventPolynomial_eq_restricted
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (active : Finset V) (event : ResponseSubtuple Value graph active → Prop) :
    eventPolynomial reference bidirected (fun tables => event (restrictTables active tables)) =
      restrictedEventPolynomial reference bidirected active event := by
  let : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  obtain ⟨region, regionOpen, zeroMember, realizes⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric at_least_two
      (fun v _ => reference v)
  apply OpenRatio.polynomials_eq_of_eval_eq_on_open ⟨0, zeroMember⟩ regionOpen
  intro theta member
  obtain ⟨m, finite, _, eqCoords⟩ := realizes theta member
  let := finite
  have has := cumulants_spec (centeredMoment bidirected m
    (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
  rw [eqCoords] at has
  rw [← event_mass_eq_eval reference m theta has,
    ← restricted_event_mass_eq_eval reference m.mechanism.toModel m.law theta has]

/-- Every event whose membership depends only on selected tables has this
same polynomial as an event on the selected tuples. -/
theorem eventPolynomial_eq_marginal_of_dependency
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (active : Finset V) (event : ResponseState Value graph → Prop)
    (depends : ∀ first second, restrictTables active first = restrictTables active second →
      (event first ↔ event second)) :
    ∃ marginal : ResponseSubtuple Value graph active → Prop,
      eventPolynomial reference bidirected event =
        restrictedEventPolynomial reference bidirected active marginal := by
  let marginal (subtuple : ResponseSubtuple Value graph active) :=
    ∃ tables, restrictTables active tables = subtuple ∧ event tables
  have lifted : event = fun tables => marginal (restrictTables active tables) := by
    funext full
    apply propext
    refine ⟨fun member => ⟨full, rfl, member⟩, ?_⟩
    rintro ⟨other, same, member⟩
    exact (depends other full same).mp member
  refine ⟨marginal, ?_⟩
  rw [lifted]
  exact eventPolynomial_eq_restricted reference symmetric at_least_two active marginal

#print axioms restricted_event_mass_eq_eval
#print axioms eventPolynomial_eq_restricted
#print axioms eventPolynomial_eq_marginal_of_dependency

end CtfLean.RestrictedResponseEventPolynomials
