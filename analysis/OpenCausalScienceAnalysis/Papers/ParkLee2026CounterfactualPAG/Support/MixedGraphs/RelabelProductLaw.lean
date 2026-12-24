import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RelabelTableLaw
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteEventSums
import Mathlib.Basic.Real.Basic

/-! Attach independent finite real noise to an arbitrary finite weighted SCM law. -/

namespace CtfLean.RelabelProductLaw

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous FiniteEventSums
open scoped BigOperators

variable {A B X Y X' Y' : Type*}

private def rectangle (p : A → Prop) (q : B → Prop) (sample : A × B) : Prop :=
  p sample.1 ∧ q sample.2

private instance rectangleDecidable (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] : DecidablePred (rectangle p q) :=
  fun sample => inferInstanceAs (Decidable (p sample.1 ∧ q sample.2))

private def productRows (left : List (A × ℝ)) (right : List (B × ℝ)) :
    List ((A × B) × ℝ) :=
  left.flatMap fun (x, w) => right.map fun (y, v) => ((x, y), w * v)

private theorem rowMass_append {p : A → Prop} [DecidablePred p]
    (left right : List (A × ℝ)) :
    rowMass p (left ++ right) = rowMass p left + rowMass p right := by
  induction left with
  | nil => simp [rowMass]
  | cons row _ ih =>
    obtain ⟨x, w⟩ := row
    simp only [List.cons_append, rowMass, ih, add_assoc]

private theorem fixedLeftRows_mass (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] (x : A) (w : ℝ) (rows : List (B × ℝ)) :
    rowMass (rectangle p q) (rows.map fun (y, v) => ((x, y), w * v)) =
      (if p x then w else 0) * rowMass q rows := by
  induction rows with
  | nil => simp [rowMass]
  | cons row _ ih =>
    obtain ⟨y, v⟩ := row
    by_cases hx : p x <;> by_cases hy : q y <;>
      simp [rowMass, rectangle, hx, hy, ih, mul_add]

private theorem productRows_mass (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] (left : List (A × ℝ)) (right : List (B × ℝ)) :
    rowMass (rectangle p q) (productRows left right) =
      rowMass p left * rowMass q right := by
  induction left with
  | nil => simp [productRows, rowMass]
  | cons row rest ih =>
    obtain ⟨x, w⟩ := row
    change rowMass (rectangle p q)
        (right.map (fun (y, v) => ((x, y), w * v)) ++ productRows rest right) =
      rowMass p ((x, w) :: rest) * rowMass q right
    rw [rowMass_append, fixedLeftRows_mass, ih]
    simp only [rowMass, add_mul]

private theorem rowMass_congr {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (same : ∀ a, p a ↔ q a) (rows : List (A × ℝ)) : rowMass p rows = rowMass q rows := by
  induction rows with
  | nil => rfl
  | cons row _ ih =>
    obtain ⟨x, w⟩ := row
    by_cases h : p x
    · simp only [rowMass, ite_eq_left h, ite_eq_left ((same x).mp h), ih]
    · have other : ¬ q x := fun h' => h ((same x).mpr h')
      simp only [rowMass, ite_eq_right h, ite_eq_right other, ih]

def product (left : FiniteLaw A ℝ) (right : FiniteLaw B ℝ) : FiniteLaw (A × B) ℝ where
  rows := productRows left.rows right.rows
  nonnegative := by
    intro entry mem
    obtain ⟨⟨x, w⟩, hx, rowMem⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨y, v⟩, rightMem, rfl⟩ := List.mem_map.mp rowMem
    exact mul_nonneg (left.nonnegative (x, w) hx) (right.nonnegative (y, v) rightMem)
  normalized := by
    have h := productRows_mass (fun (_ : A) => True) (fun (_ : B) => True) left.rows right.rows
    rw [left.normalized, right.normalized, mul_one] at h
    have same (sample : A × B) :
        True ↔ rectangle (fun _ => True) (fun _ => True) sample :=
      ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
    exact (rowMass_congr same _).trans h

theorem mass_rectangle (left : FiniteLaw A ℝ) (right : FiniteLaw B ℝ)
    (p : A → Prop) (q : B → Prop) :
    mass (product left right) (fun sample => p sample.1 ∧ q sample.2) =
      mass left p * mass right q := by
  classical
  have h := productRows_mass p q left.rows right.rows
  unfold mass eventMass
  exact (@rowMass_congr (A × B) (rectangle p q) (rectangle p q)
    (fun x => Classical.propDecidable (rectangle p q x)) (rectangleDecidable p q)
    (fun _ => Iff.rfl) _).trans h

/-- Expand an event that uses a finite-valued image of the independent
noise by the possible values of that image. -/
theorem mass_image (left : FiniteLaw A ℝ) (right : FiniteLaw B ℝ)
    [Fintype X] (image : B → X) (event : A → X → Prop) :
    mass (product left right) (fun sample => event sample.1 (image sample.2)) =
      ∑ x, mass left (fun a => event a x) * mass right (fun b => image b = x) := by
  classical
  let piece (x : X) (sample : A × B) := event sample.1 x ∧ image sample.2 = x
  have covered (sample : A × B) :
      event sample.1 (image sample.2) ↔ ∃ x ∈ (Finset.univ : Finset X).toList, piece x sample := by
    constructor
    · intro h
      exact ⟨image sample.2, Finset.mem_toList.mpr (Finset.mem_univ _), h, rfl⟩
    · rintro ⟨x, _, h, eq⟩
      exact eq.symm ▸ h
  have unique (sample : A × B) (x y : X) (_ : x ∈ (Finset.univ : Finset X).toList)
      (_ : y ∈ (Finset.univ : Finset X).toList) (hx : piece x sample) (hy : piece y sample) :
      x = y :=
    hx.2.symm.trans hy.2
  rw [eventMass_eq_sum_of_disjoint (product left right) Finset.univ.toList _ piece
    (Finset.nodup_toList _) covered unique, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [piece] using mass_rectangle left right (fun a => event a x) (fun b => image b = x)

/-- Independent pairs remain independent when augmented by independent
coordinates of a separate noise source. The two images of the original
state can have arbitrary types. -/
theorem independent_pairs (left : FiniteLaw A ℝ) (right : FiniteLaw B ℝ)
    [Fintype X'] [Fintype Y'] (f : A → X) (g : A → Y) (f' : B → X') (g' : B → Y')
    (original : Independent (mass left) f g) (noise : Independent (mass right) f' g') :
    Independent (mass (product left right))
      (fun sample => (f sample.1, f' sample.2)) (fun sample => (g sample.1, g' sample.2)) := by
  classical
  intro p q
  change mass (product left right)
      (fun sample => p (f sample.1, f' sample.2) ∧ q (g sample.1, g' sample.2)) =
    mass (product left right) (fun sample => p (f sample.1, f' sample.2)) *
      mass (product left right) (fun sample => q (g sample.1, g' sample.2))
  rw [mass_image left right (fun b => (f' b, g' b))
      (fun a xy => p (f a, xy.1) ∧ q (g a, xy.2)),
    mass_image left right f' (fun a x => p (f a, x)),
    mass_image left right g' (fun a y => q (g a, y)), Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show (fun b => (f' b, g' b) = (x, y)) = (fun b => f' b = x ∧ g' b = y) from
    by funext b; simp only [Prod.mk.injEq]]
  rw [original (fun a => p (a, x)) (fun b => q (b, y)),
    noise (fun a => a = x) (fun b => b = y)]
  ac_rfl

#print axioms mass_rectangle
#print axioms independent_pairs

end CtfLean.RelabelProductLaw
