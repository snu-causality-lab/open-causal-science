import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DomainExtension
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteProductLaw
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Sigma

/-! Independently draw one new value for every old variable-value pair. -/

namespace CtfLean.RelabelTableLaw

open WorldTerms DomainExtension FiniteExogenous KernelSemantics KernelFactorization FiniteProductLaw
open scoped BigOperators

variable {Var : Type*} {Old New : Var → Type*} {K : Type}

abbrev Fiber (extension : Extension Old New) (cell : TableCell Old) :=
  {a : New cell.1 // extension.project cell.1 a = cell.2}

noncomputable instance (extension : Extension Old New) [∀ x, Fintype (New x)]
    (cell : TableCell Old) : Fintype (Fiber extension cell) := by
  classical
  exact Fintype.ofFinite _

def tableEquiv (extension : Extension Old New) :
    ((cell : TableCell Old) → Fiber extension cell) ≃ Selection extension where
  toFun entries :=
    ⟨fun x a => (entries ⟨x, a⟩).val, fun x a => (entries ⟨x, a⟩).property⟩
  invFun selection cell :=
    ⟨selection.pick cell.1 cell.2, selection.project_pick cell.1 cell.2⟩
  left_inv entries := by
    funext cell
    cases cell
    rfl
  right_inv selection := by
    cases selection
    rfl

def blockTable (extension : Extension Old New) (block : Var → Prop)
    (selection : Selection extension) :
    (cell : {c : TableCell Old // block c.1}) → Fiber extension cell.val :=
  restrictBlock (fun cell : TableCell Old => block cell.1) ((tableEquiv extension).symm selection)

section Law

variable [∀ x, Fintype (New x)]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

noncomputable def uniform (extension : Extension Old New)
    (cell : TableCell Old) (_ : Fiber extension cell) : K :=
  (Fintype.card (Fiber extension cell) : K)⁻¹

theorem uniform_positive (extension : Extension Old New) (cell : TableCell Old)
    (value : Fiber extension cell) : 0 < (uniform extension cell value : K) := by
  have inhabited : Nonempty (Fiber extension cell) :=
    ⟨⟨extension.embed cell.1 cell.2, extension.project_embed cell.1 cell.2⟩⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr inhabited))

theorem uniform_normalized (extension : Extension Old New) (cell : TableCell Old) :
    ∑ value : Fiber extension cell, (uniform extension cell value : K) = 1 := by
  classical
  have inhabited : Nonempty (Fiber extension cell) :=
    ⟨⟨extension.embed cell.1 cell.2, extension.project_embed cell.1 cell.2⟩⟩
  have positive : 0 < (Fintype.card (Fiber extension cell) : K) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr inhabited)
  simp [uniform, nsmul_eq_mul, positive.ne']

variable [Fintype Var] [∀ x, Fintype (Old x)]

/-- The finite product of independent arbitrary normalized fiber marginals,
transported to the selection table used by SCM decoration. -/
noncomputable def ofMarginals (extension : Extension Old New)
    (weight : (cell : TableCell Old) → Fiber extension cell → K)
    (nonnegative : ∀ cell a, 0 ≤ weight cell a)
    (normalized : ∀ cell, ∑ a, weight cell a = 1) : FiniteLaw (Selection extension) K := by
  classical
  let e := tableEquiv extension
  let law := probabilityOfMass (productWeight weight)
    (fun point => Finset.prod_nonneg (fun cell _ => nonnegative cell (point cell)))
    (product_normalized weight normalized)
  letI : Fintype (Selection extension) := Fintype.ofEquiv _ e
  exact WeightedCompression.ofProbability (law.map e) Finset.univ.toList
    (Finset.nodup_toList _) (fun choice => Finset.mem_toList.mpr (Finset.mem_univ choice))

theorem ofMarginals_mass (extension : Extension Old New)
    (weight : (cell : TableCell Old) → Fiber extension cell → K)
    (nonnegative : ∀ cell a, 0 ≤ weight cell a)
    (normalized : ∀ cell, ∑ a, weight cell a = 1) :
    mass (ofMarginals extension weight nonnegative normalized) =
      (by classical exact pushforward (finiteMass (productWeight weight)) (tableEquiv extension)) := by
  classical
  simp only [ofMarginals, WeightedCompression.ofProbability_mass,
    FinitelyAdditiveProbability.map, probabilityOfMass]

theorem ofMarginals_independent (extension : Extension Old New)
    (weight : (cell : TableCell Old) → Fiber extension cell → K)
    (nonnegative : ∀ cell a, 0 ≤ weight cell a)
    (normalized : ∀ cell, ∑ a, weight cell a = 1)
    (left right : Var → Prop) (disjoint : ∀ x, left x → ¬ right x) :
    Independent (mass (ofMarginals extension weight nonnegative normalized))
      (blockTable extension left) (blockTable extension right) := by
  classical
  rw [ofMarginals_mass]
  intro leftEvent rightEvent
  simpa only [pushforward, blockTable, Equiv.symm_apply_apply] using
    product_independent_blocks weight normalized (fun cell => left cell.1)
      (fun cell => right cell.1) (fun cell => disjoint cell.1) leftEvent rightEvent

theorem ofMarginals_fullSupport (extension : Extension Old New)
    (weight : (cell : TableCell Old) → Fiber extension cell → K)
    (positive : ∀ cell a, 0 < weight cell a)
    (normalized : ∀ cell, ∑ a, weight cell a = 1) (choice : Selection extension) :
    0 < mass (ofMarginals extension weight (fun cell a => (positive cell a).le) normalized)
      (fun selection => selection = choice) := by
  classical
  rw [ofMarginals_mass]
  exact finiteMass_pos_of_point (productWeight weight)
    (fun point => Finset.prod_nonneg (fun cell _ => (positive cell (point cell)).le)) _
    ((tableEquiv extension).symm choice) ((tableEquiv extension).apply_symm_apply choice)
    (Finset.prod_pos (fun cell _ => positive cell _))

noncomputable def uniformLaw (extension : Extension Old New) :
    FiniteLaw (Selection extension) K :=
  ofMarginals extension (uniform extension)
    (fun cell a => (uniform_positive extension cell a).le) (uniform_normalized extension)

theorem uniformLaw_independent (extension : Extension Old New)
    (left right : Var → Prop) (disjoint : ∀ x, left x → ¬ right x) :
    Independent (mass (uniformLaw extension : FiniteLaw _ K))
      (blockTable extension left) (blockTable extension right) :=
  ofMarginals_independent extension _ _ _ left right disjoint

theorem uniformLaw_fullSupport (extension : Extension Old New) (choice : Selection extension) :
    0 < mass (uniformLaw extension : FiniteLaw _ K) (fun selection => selection = choice) :=
  ofMarginals_fullSupport extension _ (uniform_positive extension) _ choice

end Law

#print axioms uniformLaw_independent
#print axioms uniformLaw_fullSupport

end CtfLean.RelabelTableLaw
