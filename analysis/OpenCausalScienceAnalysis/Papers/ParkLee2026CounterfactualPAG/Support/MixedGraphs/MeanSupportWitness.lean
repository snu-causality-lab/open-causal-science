import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BidirectedPairLabels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedPolynomialDegrees

/-! Positive vertex degree after singleton specialization provides an
actual singleton coordinate in the polynomial support. -/

namespace CtfLean.MeanSupportWitness

open CompleteMomentLabels WeightedPolynomialDegrees BlockMomentDerivatives
open BidirectedPairLabels ZeroSpecializationDegrees MvPolynomial
open scoped BigOperators

theorem variable_of_positive_argument_degree {I V K : Type*} [DecidableEq V] [CommSemiring K]
    (scope : I → Finset V) (v : V) (p : MvPolynomial I K)
    (positive : 0 < p.weightedTotalDegree (argumentWeight scope v)) :
    ∃ i ∈ p.vars, v ∈ scope i := by
  classical
  by_contra none
  have zeroDegree : p.weightedTotalDegree (argumentWeight scope v) ≤ 0 := by
    apply (degree_le_iff _ _ _).mpr
    intro exponent present
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine le_of_eq (Finset.sum_eq_zero ?_)
    intro j listed
    have var := (mem_vars_iff_mem_support j).mpr ⟨exponent, present, listed⟩
    have notScope : v ∉ scope j := fun inScope => none ⟨j, var, inScope⟩
    simp [argumentWeight, notScope]
  exact (not_lt_of_ge zeroDegree) positive

variable {V : Type} {Old : V → Type} {admissible : Finset V → Prop}

theorem meanSpecialize_used_is_singleton (p : Polynomial admissible Old) (i : Label admissible Old)
    (used : i ∈ (meanSpecialize p).vars) : i.1.val.card = 1 := by
  classical
  unfold meanSpecialize zeroSpecialize at used
  obtain ⟨j, _, present⟩ := mem_vars_bind₁ _ _ used
  by_cases singleton : j.1.val.card = 1
  · simp only [ite_eq_left singleton, vars_X, Finset.mem_singleton] at present
    exact present.symm ▸ singleton
  · simp [singleton] at present

variable [DecidableEq V]

theorem meanSpecialize_vertexKey_witness (bidirected : V → V → Prop) (v : V)
    (p : Polynomial (Connected bidirected) Old)
    (positive : 0 < (meanSpecialize p).weightedTotalDegree (argumentWeight vertices v)) :
    ∃ index : Old v, vertexKey bidirected v index ∈ (meanSpecialize p).vars := by
  obtain ⟨label, used, involves⟩ := variable_of_positive_argument_degree vertices v (meanSpecialize p) positive
  have singleton := meanSpecialize_used_is_singleton p label used
  obtain ⟨w, single⟩ := Finset.card_eq_one.mp singleton
  have equal : v = w := Finset.mem_singleton.mp (single ▸ involves)
  subst w
  obtain ⟨B, indices⟩ := label
  have blockEq : B = ⟨{v}, ControlledTau.singleton_connected bidirected v⟩ := Subtype.ext single
  subst B
  let index := indices ⟨v, Finset.mem_singleton_self v⟩
  refine ⟨index, ?_⟩
  have same : vertexKey bidirected v index =
      ⟨⟨{v}, ControlledTau.singleton_connected bidirected v⟩, indices⟩ := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      funext site
      obtain ⟨x, mem⟩ := site
      have atV : x = v := Finset.mem_singleton.mp mem
      subst x
      rfl
  rwa [same]

#print axioms variable_of_positive_argument_degree
#print axioms meanSpecialize_used_is_singleton
#print axioms meanSpecialize_vertexKey_witness

end CtfLean.MeanSupportWitness
