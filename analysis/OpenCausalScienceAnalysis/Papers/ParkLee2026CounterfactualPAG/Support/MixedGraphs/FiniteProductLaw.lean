import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedCompression
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-! Finite heterogeneous independent root laws in the same probability
representation as the SCM semantics. -/

namespace CtfLean.FiniteProductLaw

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open scoped BigOperators

variable {K : Type} {Root : Type*} {RootValue : Root → Type*}

noncomputable def finiteMass {A : Type*} [Fintype A] [AddCommMonoid K]
    (weight : A → K) (event : A → Prop) : K := by
  classical
  exact ∑ a, if event a then weight a else 0

theorem finiteMass_pos_of_point {A : Type*} [Fintype A] [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (weight : A → K) (nonnegative : ∀ a, 0 ≤ weight a)
    (event : A → Prop) (point : A) (inEvent : event point) (positive : 0 < weight point) :
    0 < finiteMass weight event := by
  classical
  unfold finiteMass
  apply Finset.sum_pos'
  · intro a _
    by_cases h : event a <;> simp [h, nonnegative a]
  · exact ⟨point, Finset.mem_univ point, by simpa only [ite_eq_left inEvent] using positive⟩

noncomputable def probabilityOfMass {A : Type*} [Fintype A] [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (weight : A → K) (nonnegative : ∀ a, 0 ≤ weight a)
    (total : ∑ a, weight a = 1) : FinitelyAdditiveProbability A K where
  mass := finiteMass weight
  empty := by classical simp [finiteMass]
  total := by classical simpa [finiteMass] using total
  nonnegative event := by
    classical
    unfold finiteMass
    apply Finset.sum_nonneg
    intro a _
    by_cases h : event a <;> simp [h, nonnegative a]
  add_union left right disjoint := by
    classical
    simp only [finiteMass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases leftHolds : left a
    · have notRight : ¬ right a := fun h => disjoint a ⟨leftHolds, h⟩
      simp [leftHolds, notRight]
    · by_cases rightHolds : right a <;> simp [leftHolds, rightHolds]

section Product

variable [Fintype Root] [DecidableEq Root] [∀ root, Fintype (RootValue root)]
variable [CommSemiring K]

def productWeight (weight : (root : Root) → RootValue root → K)
    (point : (root : Root) → RootValue root) : K :=
  ∏ root, weight root (point root)

theorem product_normalized (weight : (root : Root) → RootValue root → K)
    (normalized : ∀ root, ∑ a, weight root a = 1) :
    ∑ point, productWeight weight point = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum weight]
  simp [normalized]

omit [DecidableEq Root] in
private theorem product_by_complement (f : Root → K) (kept : Root → Prop) [DecidablePred kept] :
    (∏ r, f r) = (∏ r : Subtype kept, f r.val) * ∏ r : {r // ¬ kept r}, f r.val := by
  have subtypeProduct (p : Root → Prop) [DecidablePred p] :
      (∏ r ∈ (Finset.univ : Finset Root) with p r, f r) = ∏ r : Subtype p, f r.val := by
    have full : (Finset.univ : Finset Root).subtype p = (Finset.univ : Finset (Subtype p)) := by
      ext x
      simp
    rw [← full]
    exact (Finset.prod_subtype_eq_prod_filter (s := Finset.univ) f).symm
  rw [← subtypeProduct kept, ← subtypeProduct (fun r => ¬ kept r)]
  exact (Finset.prod_filter_mul_prod_filter_not Finset.univ kept f).symm

theorem expectation_splits_at_complement (weight : (root : Root) → RootValue root → K)
    (kept : Root → Prop) [DecidablePred kept]
    (left : ((r : Subtype kept) → RootValue r.val) → K)
    (right : ((r : {r // ¬ kept r}) → RootValue r.val) → K) :
    (∑ point, productWeight weight point *
      (left (restrictBlock kept point) * right (restrictBlock (fun r => ¬ kept r) point))) =
      (∑ a, productWeight (fun r : Subtype kept => weight r.val) a * left a) *
      (∑ b, productWeight (fun r : {r // ¬ kept r} => weight r.val) b * right b) := by
  let e := Equiv.piEquivPiSubtypeProd kept RootValue
  calc
    _ = ∑ p : ((r : Subtype kept) → RootValue r.val) ×
          ((r : {r // ¬ kept r}) → RootValue r.val), (productWeight (fun r : Subtype kept => weight r.val) p.1 * left p.1) *
        (productWeight (fun r : {r // ¬ kept r} => weight r.val) p.2 * right p.2) := by
      apply Finset.sum_equiv e (fun _ => by simp)
      intro point _
      change (∏ r, weight r (point r)) *
          (left (restrictBlock kept point) * right (restrictBlock (fun r => ¬ kept r) point)) =
        (productWeight _ (e point).1 * left (e point).1) *
          (productWeight _ (e point).2 * right (e point).2)
      rw [product_by_complement _ kept]
      simp only [productWeight, e, Equiv.piEquivPiSubtypeProd_apply]
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul]

theorem product_independent_complement (weight : (root : Root) → RootValue root → K)
    (normalized : ∀ root, ∑ a, weight root a = 1) (kept : Root → Prop) :
    Independent (finiteMass (productWeight weight)) (restrictBlock kept)
      (restrictBlock (fun r => ¬ kept r)) := by
  classical
  intro leftEvent rightEvent
  let left (a : (r : Subtype kept) → RootValue r.val) : K := if leftEvent a then 1 else 0
  let right (b : (r : {r // ¬ kept r}) → RootValue r.val) : K := if rightEvent b then 1 else 0
  have leftMarginal : finiteMass (productWeight weight) (leftEvent ∘ restrictBlock kept) =
      ∑ a, productWeight (fun r : Subtype kept => weight r.val) a * left a := by
    have split := expectation_splits_at_complement weight kept left (fun _ => 1)
    have other : ∑ b : (r : {r // ¬ kept r}) → RootValue r.val,
        productWeight (fun r : {r // ¬ kept r} => weight r.val) b = 1 :=
      product_normalized _ (fun r => normalized r.val)
    simp only [mul_one, other] at split
    rw [← split]
    unfold finiteMass
    apply Finset.sum_congr rfl
    intro point _
    by_cases h : leftEvent (restrictBlock kept point) <;> simp [left, h]
  have rightMarginal :
      finiteMass (productWeight weight) (rightEvent ∘ restrictBlock (fun r => ¬ kept r)) =
      ∑ b, productWeight (fun r : {r // ¬ kept r} => weight r.val) b * right b := by
    have split := expectation_splits_at_complement weight kept (fun _ => 1) right
    have other : ∑ a : (r : Subtype kept) → RootValue r.val,
        productWeight (fun r : Subtype kept => weight r.val) a = 1 :=
      product_normalized _ (fun r => normalized r.val)
    simp only [one_mul, mul_one, other] at split
    rw [← split]
    unfold finiteMass
    apply Finset.sum_congr rfl
    intro point _
    by_cases h : rightEvent (restrictBlock (fun r => ¬ kept r) point) <;>
      simp [right, h]
  change finiteMass (productWeight weight)
      (fun point => leftEvent (restrictBlock kept point) ∧
        rightEvent (restrictBlock (fun r => ¬ kept r) point)) =
    finiteMass _ (leftEvent ∘ restrictBlock kept) *
      finiteMass _ (rightEvent ∘ restrictBlock (fun r => ¬ kept r))
  rw [leftMarginal, rightMarginal, ← expectation_splits_at_complement weight kept left right]
  unfold finiteMass
  apply Finset.sum_congr rfl
  intro point _
  by_cases hl : leftEvent (restrictBlock kept point) <;>
    by_cases hr : rightEvent (restrictBlock (fun r => ¬ kept r) point) <;>
    simp [left, right, hl, hr]

theorem product_independent_blocks (weight : (root : Root) → RootValue root → K)
    (normalized : ∀ root, ∑ a, weight root a = 1) (left right : Root → Prop)
    (disjoint : ∀ root, left root → ¬ right root) :
    Independent (finiteMass (productWeight weight)) (restrictBlock left) (restrictBlock right) :=
  (product_independent_complement weight normalized left).map id
    (fun a (r : Subtype right) => a ⟨r.val, fun h => disjoint r.val h r.property⟩)

end Product

section Weighted
variable [Fintype Root] [DecidableEq Root] [∀ root, Fintype (RootValue root)]
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The independent product of the specified real or rational finite root marginals. -/
noncomputable def ofProduct (weight : (root : Root) → RootValue root → K)
    (nonnegative : ∀ r a, 0 ≤ weight r a) (normalized : ∀ r, ∑ a, weight r a = 1) :
    FiniteLaw ((root : Root) → RootValue root) K :=
  let law := probabilityOfMass (productWeight weight)
    (fun point => Finset.prod_nonneg (fun r _ => nonnegative r (point r)))
    (product_normalized weight normalized)
  WeightedCompression.ofProbability law Finset.univ.toList (Finset.nodup_toList _)
    (fun point => Finset.mem_toList.mpr (Finset.mem_univ point))

theorem ofProduct_mass (weight : (root : Root) → RootValue root → K)
    (nonnegative : ∀ r a, 0 ≤ weight r a) (normalized : ∀ r, ∑ a, weight r a = 1) :
    mass (ofProduct weight nonnegative normalized) = finiteMass (productWeight weight) :=
  by simp only [ofProduct, WeightedCompression.ofProbability_mass, probabilityOfMass]

end Weighted

#print axioms ofProduct_mass
#print axioms product_independent_blocks

end CtfLean.FiniteProductLaw
