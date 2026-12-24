import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextRatios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Batteries.Tactic.OpenPrivate

/-! A prefix ratio only sees districts that touch a newly included
vertex, for arbitrary scopes where the local-state factorization holds. -/

namespace CtfLean.PAGOrdinaryPrefixRatioFactorization

open BowDownward LatentProjection FiniteExogenous KernelSemantics KernelFactorization
open PAGParallelContextRatios WorldTerms
open scoped BigOperators

open private touches_of_new untouched_separated from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextRatios

variable {V : Type} {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}

private theorem prefix_ratio_equals_touching_district_ratio (diagram : Diagram V)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (independent : ∀ X Y, Nonadjacent (Spouses diagram) X Y →
      Independent (mass law) (model.stateBlock X) (model.stateBlock Y))
    {larger smaller : Finset V} (subset : smaller ⊆ larger)
    (row : Valuation Value) (positive : 0 < observedMass model.toModel law row) :
    kernelMass model.toModel law (· ∈ larger) row /
        kernelMass model.toModel law (· ∈ smaller) row =
      kernelMass model.toModel law (touches diagram larger smaller) row /
        kernelMass model.toModel law (fun x => x ∈ smaller ∧ touches diagram larger smaller x) row := by
  classical
  let P := touches diagram larger smaller
  let S : V → Prop := fun x => x ∈ smaller ∧ P x
  let R : V → Prop := fun x => x ∈ larger ∧ ¬ P x
  have before : (· ∈ smaller) = fun x => S x ∨ R x := by
    funext x
    apply propext
    exact ⟨fun active => if h : P x then .inl ⟨active,h⟩ else .inr ⟨subset active,h⟩,
      fun h => h.elim And.left (fun out => Classical.byContradiction
        (fun notBefore => out.2 (touches_of_new diagram larger smaller out.1 notBefore)))⟩
  have after : (· ∈ larger) = fun x => P x ∨ R x := by
    funext x
    apply propext
    exact ⟨fun active => if h : P x then .inl h else .inr ⟨active,h⟩,
      fun h => h.elim And.left And.left⟩
  have separates : Nonadjacent (Spouses diagram) P R := untouched_separated diagram larger smaller
  have separatesBefore : Nonadjacent (Spouses diagram) S R :=
    ⟨fun x held => separates.1 x held.2,fun x y held => separates.2 x y held.2⟩
  let Q := fun scope => kernelMass model.toModel law scope row
  have top : Q (· ∈ larger) = Q P * Q R := by
    unfold Q
    rw [after]
    exact kernelMass_split model law _ _ row (independent _ _ separates)
  have bottom : Q (· ∈ smaller) = Q S * Q R := by
    unfold Q
    rw [before]
    exact kernelMass_split model law _ _ row (independent _ _ separatesBefore)
  change Q (· ∈ larger) / Q (· ∈ smaller) = Q P / Q S
  rw [top,bottom]
  have sPositive : 0 < Q S := positive_kernel_of_positive_observation _ law _ row positive
  have rPositive : 0 < Q R := positive_kernel_of_positive_observation _ law _ row positive
  field_simp [ne_of_gt sPositive,ne_of_gt rPositive]

/-- If the touched mechanism rows avoid changed variables, their
kernel prefix ratio is invariant under the change. -/
theorem prefix_ratio_invariant_of_untouched_rows (diagram : Diagram V)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (independent : ∀ X Y, Nonadjacent (Spouses diagram) X Y →
      Independent (mass law) (model.stateBlock X) (model.stateBlock Y))
    {larger smaller changed : Finset V} (subset : smaller ⊆ larger)
    (outputs : ∀ x, touches diagram larger smaller x → x ∉ changed)
    (parents : ∀ p ∈ changed, ∀ x, touches diagram larger smaller x → ¬ graph.parent p x)
    (row other : Valuation Value) (equalsOff : ∀ x, x ∉ changed → row x = other x)
    (positive : ∀ v, 0 < observedMass model.toModel law v) :
    kernelMass model.toModel law (· ∈ larger) row /
        kernelMass model.toModel law (· ∈ smaller) row =
      kernelMass model.toModel law (· ∈ larger) other /
        kernelMass model.toModel law (· ∈ smaller) other := by
  rw [prefix_ratio_equals_touching_district_ratio diagram model law independent subset row (positive row),
    prefix_ratio_equals_touching_district_ratio diagram model law independent subset other (positive other)]
  have agrees {scope : V → Prop} (within : ∀ x, scope x → touches diagram larger smaller x) :
      kernelMass model.toModel law scope row = kernelMass model.toModel law scope other := by
    apply kernelMass_eq_of_equal_retained_and_external_rows model.toModel law scope row other
    · exact fun x holds => equalsOff x (outputs x (within x holds))
    · rintro p _ ⟨x, held, arrow⟩
      exact equalsOff p (fun changedHere => parents p changedHere x (within x held) arrow)
  rw [agrees (fun _ => id), agrees (fun _ => And.right)]

theorem prefix_ratio_product (f : Nat → ℝ) (positive : ∀ n, 0 < f n) (c : Nat) :
    (∏ i ∈ Finset.range c, f (i + 1) / f i) = f c / f 0 := by
  induction c with
  | zero => simp [ne_of_gt (positive 0)]
  | succ c ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [ne_of_gt (positive 0),ne_of_gt (positive c)]

/-- Common numerator divided by the actual touching-district kernel,
at a common row, after separating the two prefix contributions. -/
theorem group_product_division
    (D R : Nat → ℝ) (c : Nat) (group : Finset Nat)
    (subset : group ⊆ Finset.range c) (nonzero : ∀ i, D i ≠ 0) :
    (∏ i ∈ group, D i * R i) / (∏ i ∈ Finset.range c, D i) =
    (∏ i ∈ group, R i) / (∏ i ∈ Finset.range c \ group, D i) := by
  classical
  rw [Finset.prod_mul_distrib,← Finset.prod_sdiff (f := D) subset]
  field_simp [Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i)]

#print axioms prefix_ratio_invariant_of_untouched_rows
#print axioms prefix_ratio_product
#print axioms group_product_division

end CtfLean.PAGOrdinaryPrefixRatioFactorization
