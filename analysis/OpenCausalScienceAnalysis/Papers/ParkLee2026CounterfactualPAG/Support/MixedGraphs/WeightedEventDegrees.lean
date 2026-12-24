import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedPolynomialDegrees
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ResponseEventPolynomials

/-! A partition moment has weighted degree at most one at every
argument vertex, and zero at vertices outside its active set. -/

namespace CtfLean.WeightedEventDegrees

open WorldTerms FiniteExogenous CompleteMomentLabels CombinatorialCumulants
open PartitionContraction AffinePartitionMoments WeightedPolynomialDegrees
open ResponseEventPolynomials MvPolynomial
open scoped BigOperators

variable {V : Type} [DecidableEq V] [Fintype V]
variable {Old New : V → Type} [∀ v, Fintype (Old v)]
variable {admissible : Finset V → Prop}

private abbrev weightAt (v : V) : Label admissible Old → ℕ :=
  argumentWeight vertices v

private def vertexBound (v : V) (B : Finset V) : ℕ :=
  if v ∈ B then 1 else 0

omit [Fintype V] in
private theorem affineCumulant_degree (weights : ∀ v, New v → Option (Old v) → ℝ)
    (vertex : V) (B : Finset V) (requested : (v : ↥B) → New v.val) :
    (contract (withConstant (zeroExtend (admissible := admissible) X))
      (fun v label opt => C (weights v label opt)) B requested).weightedTotalDegree
      (weightAt vertex) ≤ vertexBound vertex B := by
  classical
  unfold contract
  apply degree_sum_le
  intro chosen _
  have constantsDegree :
      weightedTotalDegree (weightAt vertex)
        (∏ v : ↥B, C (σ := Label admissible Old) (weights v.val (requested v) (chosen v))) ≤ 0 := by
    simpa only [Finset.sum_const_zero] using
      (degree_prod_le (weightAt (admissible := admissible) (Old := Old) vertex) Finset.univ
        (fun v : ↥B => C (weights v.val (requested v) (chosen v))) (fun _ => 0)
        (fun v _ => (degree_C _ _).le))
  have cumulantDegree : weightedTotalDegree (weightAt vertex)
      (withConstant (zeroExtend (admissible := admissible)
        (X : Label admissible Old → MvPolynomial (Label admissible Old) ℝ)) B chosen) ≤
          vertexBound vertex B := by
    unfold withConstant
    split
    next all =>
      unfold zeroExtend
      split
      · rw [degree_X]
        exact le_refl _
      · rw [weightedTotalDegree_zero]
        exact Nat.zero_le _
    next absent =>
      split
      · rw [← map_one C, degree_C]
        exact Nat.zero_le _
      · rw [weightedTotalDegree_zero]
        exact Nat.zero_le _
  apply (degree_mul_le _ _ _).trans
  simpa only [add_zero] using Nat.add_le_add cumulantDegree constantsDegree

omit [Fintype V] in
private theorem partition_vertex_weight {active : Finset V} (p : Partition active) (v : V) :
    (∑ B ∈ p.val.attach, vertexBound v B.val) = vertexBound v active := by
  classical
  by_cases inActive : v ∈ active
  · obtain ⟨B, present, inBlock⟩ := (p.property.2.2 v).mp inActive
    rw [Finset.sum_eq_single (⟨B, present⟩ : ↥p.val)]
    · have member : v ∈ B := inBlock
      simp [vertexBound, member, inActive]
    · intro D _ different
      have notInD : v ∉ D.val := fun inD =>
        Finset.disjoint_left.mp
          (p.property.2.1 D.val D.property B present (fun same => different (Subtype.ext same)))
          inD inBlock
      simp [vertexBound, notInD]
    · intro notPresent
      exact (notPresent (Finset.mem_attach _ _)).elim
  · have noContrib (B : ↥p.val) : v ∉ B.val :=
      fun inB => inActive (part_subset p B inB)
    simp [vertexBound, noContrib, inActive]

theorem affineMomentPolynomial_degree (weights : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val) (vertex : V) :
    (affineMomentPolynomial (admissible := admissible) weights active requested).weightedTotalDegree
      (weightAt vertex) ≤ vertexBound vertex active := by
  classical
  unfold affineMomentPolynomial partitionMoment
  apply degree_sum_le
  intro p _
  unfold partProduct
  refine (degree_prod_le _ _ _ (fun piece : ↥p.val => vertexBound vertex piece.val)
    (fun piece _ => affineCumulant_degree _ _ _ _)).trans ?_
  exact (partition_vertex_weight p vertex).le

theorem scope_subset_active (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    {i : Label admissible Old}
    (used : i ∈ (affineMomentPolynomial coeff active requested).vars) :
    vertices i ⊆ active := by
  intro v member
  by_contra outside
  have positive := positive_degree_of_variable vertices v used member
  have bound := affineMomentPolynomial_degree (admissible := admissible) coeff active requested v
  simp only [vertexBound, ite_eq_right outside] at bound
  exact (not_lt_of_ge bound) positive

section ResponseEvent

variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

theorem eventPolynomial_degree (reference : Valuation Value) (bidirected : V → V → Prop)
    (event : ResponseState Value graph → Prop) (vertex : V) :
    (eventPolynomial reference bidirected event).weightedTotalDegree (argumentWeight vertices vertex) ≤ 1 := by
  classical
  unfold eventPolynomial
  apply degree_sum_le
  intro tables _
  split
  · apply (affineMomentPolynomial_degree _ _ _ _).trans
    simp [vertexBound]
  · simp [weightedTotalDegree_zero]

theorem event_factor_scopes_disjoint (reference : Valuation Value) (bidirected : V → V → Prop)
    (event : ResponseState Value graph → Prop)
    {p q : MvPolynomial (Label (Connected bidirected)
      (ControlledCumulantMap.Basis (graph := graph) reference)) ℝ}
    (pNonzero : p ≠ 0) (qNonzero : q ≠ 0)
    (factors : eventPolynomial reference bidirected event = p * q)
    {i j} (inP : i ∈ p.vars) (inQ : j ∈ q.vars) : Disjoint (vertices i) (vertices j) :=
  disjoint_scopes_of_bounded_product vertices pNonzero qNonzero
    (fun vertex => factors ▸ eventPolynomial_degree reference bidirected event vertex) inP inQ

end ResponseEvent

#print axioms affineMomentPolynomial_degree
#print axioms scope_subset_active
#print axioms eventPolynomial_degree
#print axioms event_factor_scopes_disjoint

end CtfLean.WeightedEventDegrees
