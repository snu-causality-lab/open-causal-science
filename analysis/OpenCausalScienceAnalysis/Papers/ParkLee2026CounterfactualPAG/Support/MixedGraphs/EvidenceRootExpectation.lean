import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceRootModel
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FairSignProductMean

/-!
Compute mixed moments in the actual finite root-product SCM by integrating
the private roots at the observed local sign configurations and then the
independent fair signs.
-/

namespace CtfLean.EvidenceRootExpectation

open WorldTerms FiniteExogenous FiniteProductLaw LocalResponseTables
open BlockSelectionExpansion EdgeSignMoments EvidenceRootModel FairSignProductMean
open scoped BigOperators

variable {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex] {n : Nat}
variable {Value : Vertex → Type} {graph : Graph Vertex}
variable [∀ v, Fintype (ResponseTable Value graph v)]

omit [DecidableEq Vertex] in
private theorem product_over_active (active : Finset Vertex) (f : Vertex → ℝ) (g : ↥active → ℝ)
    (inside : ∀ v (member : v ∈ active), f v = g ⟨v, member⟩)
    (outside : ∀ v, v ∉ active → f v = 1) :
    (∏ v, f v) = ∏ site : ↥active, g site := by
  calc
    _ = ∏ v ∈ active, f v := (Finset.prod_subset active.subset_univ (fun v _ => outside v)).symm
    _ = ∏ site : ↥active, f site.val := (Finset.prod_coe_sort active f).symm
    _ = _ := Finset.prod_congr rfl (fun site _ => inside site.val site.property)

/-- Expectation under the joint finite root weight of the compiled SCM. -/
theorem mixed_expectation_eq_sign_average (edges : Edges Vertex n)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ r, conditional v config r = 1)
    (active : Finset Vertex)
    (observable : (site : ↥active) → ResponseTable Value graph site.val → ℝ) :
    (∑ point : State edges Value graph,
      productWeight (rootWeight edges conditional) point *
        ∏ site : ↥active, observable site (responseState (model edges).toModel point site.val)) =
      fieldFairMean fun bits => ∏ site : ↥active, ∑ r,
        conditional site.val (incidentConfig edges bits site.val) r * observable site r := by
  classical
  let extend (v : Vertex) (r : ResponseTable Value graph v) : ℝ :=
    if activeHere : v ∈ active then observable ⟨v, activeHere⟩ r else 1
  have active_product (tables : ResponseState Value graph) :
      (∏ v, extend v (tables v)) = ∏ site : ↥active, observable site (tables site.val) := by
    apply product_over_active
    · intro v member
      exact dite_eq_left member
    · intro v nonmember
      exact dite_eq_right nonmember
  have inner_sum (bits : Signs n) :
      (∑ candidate : (v : Vertex) → LocalSigns edges v → ResponseTable Value graph v,
        privateJointMass conditional candidate *
          ∏ v, extend v (candidate v (incidentConfig edges bits v))) =
      ∏ site : ↥active, ∑ r, conditional site.val (incidentConfig edges bits site.val) r * observable site r := by
    rw [private_joint_lookup_expectation conditional normalized (incidentConfig edges bits) extend]
    apply product_over_active
    · intro v member
      simp only [extend, dite_eq_left member]
    · intro v nonmember
      simp only [extend, dite_eq_right nonmember, mul_one, normalized]
  rw [fieldFairMean_eq_product_weights]
  calc
    _ = ∑ pair : Signs n × ((v : Vertex) → LocalSigns edges v → ResponseTable Value graph v),
        (∏ _ : Fin n, (1 : ℝ) / 2) *
          (privateJointMass conditional pair.2 *
            ∏ v, extend v (pair.2 v (incidentConfig edges pair.1 v))) := by
      let equiv := Equiv.sumPiEquivProdPi (RootValue edges Value graph)
      apply Finset.sum_equiv equiv
        (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
      intro point _
      change productWeight (rootWeight edges conditional) point *
          (∏ site : ↥active, observable site (responseState (model edges).toModel point site.val)) =
        (∏ _ : Fin n, (1 : ℝ) / 2) *
          (privateJointMass conditional (privateTables point) *
            ∏ v, extend v (privateTables point v (incidentConfig edges (edgeBits point) v)))
      rw [← active_product (responseState (model edges).toModel point), table_read]
      unfold productWeight
      rw [Fintype.prod_sum_type, mul_assoc]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro bits _
      rw [← Finset.mul_sum, inner_sum bits]

#print axioms mixed_expectation_eq_sign_average

end CtfLean.EvidenceRootExpectation
