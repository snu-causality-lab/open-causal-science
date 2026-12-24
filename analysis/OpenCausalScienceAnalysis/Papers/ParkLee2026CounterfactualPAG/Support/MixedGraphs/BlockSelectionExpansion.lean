import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EdgeSignMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

/-!
Finite expansion of products of linear sign perturbations in the Evidence
open realization. The same edge roots as EdgeSignMoments are integrated
over a characteristic-zero field.
-/

namespace CtfLean.BlockSelectionExpansion

open CtfLean.EdgeSignMoments
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

def fieldFairMean : {n : Nat} → ((Fin n → Bool) → K) → K
  | 0, f => f Fin.elim0
  | n + 1, f => (1 / 2) *
    (fieldFairMean (n := n) (fun tail => f (Fin.cases false tail)) +
      fieldFairMean (n := n) (fun tail => f (Fin.cases true tail)))

theorem fieldFairMean_cast {n : Nat} (f : (Fin n → Bool) → Rat) :
    fieldFairMean (fun bits => (f bits : K)) = (fairMean f : K) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fieldFairMean, fairMean, ih, Rat.cast_mul, Rat.cast_add,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

omit [CharZero K] in
private theorem fieldFairMean_zero (n : Nat) :
    fieldFairMean (K := K) (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fieldFairMean, ih, add_zero, mul_zero]

private theorem fieldFairMean_add {n : Nat} (f g : (Fin n → Bool) → K) :
    fieldFairMean (fun bits => f bits + g bits) = fieldFairMean f + fieldFairMean g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fieldFairMean, ih]
    ring

private theorem fieldFairMean_scale {n : Nat} (scalar : K) (f : (Fin n → Bool) → K) :
    fieldFairMean (fun bits => scalar * f bits) = scalar * fieldFairMean f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fieldFairMean, ih]
    ring

private theorem fieldFairMean_sum {n : Nat} {α : Type*} (terms : Finset α)
    (f : α → (Fin n → Bool) → K) :
    fieldFairMean (fun bits => ∑ term ∈ terms, f term bits) =
      ∑ term ∈ terms, fieldFairMean (f term) := by
  classical
  induction terms using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, fieldFairMean_zero]
  | insert term rest fresh ih => simp only [Finset.sum_insert fresh, fieldFairMean_add, ih]

section Regroup

variable {Vertex Label Site : Type*} [DecidableEq Vertex] [DecidableEq Label]
variable [Fintype Label] [Fintype Site] {n : Nat}

def choiceFiber (place : Site → Vertex) (choice : Site → Label) (key : Label) : Finset Vertex :=
  ((Finset.univ.filter fun site => choice site = key).image place)

def chosenSign (edges : Edges Vertex n) (label : Fin n → Label)
    (v : Vertex) (key : Label) (bits : Signs n) : Rat :=
  vertexSign edges v (fun e => decide (label e = key) && bits e)

private theorem selectedProduct_list (edges : Edges Vertex n) (selected : List Vertex) (bits : Signs n) :
    selectedProduct edges selected bits = (selected.map fun v => vertexSign edges v bits).prod := by
  induction selected with
  | nil => rfl
  | cons v rest ih =>
    change vertexSign edges v bits * selectedProduct edges rest bits =
      vertexSign edges v bits * (rest.map fun w => vertexSign edges w bits).prod
    exact congrArg (vertexSign edges v bits * ·) ih

omit [Fintype Label] in
private theorem collectionsProduct_list (edges : Edges Vertex n) (label : Fin n → Label)
    (keys : List Label) (selected : Label → List Vertex) (bits : Signs n) :
    collectionsProduct edges label keys selected bits =
      (keys.map fun key => ((selected key).map fun v => chosenSign edges label v key bits).prod).prod := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    change selectedProduct edges (selected key) (fun e => decide (label e = key) && bits e) *
        collectionsProduct edges label rest selected bits =
      ((selected key).map fun v => chosenSign edges label v key bits).prod *
        (rest.map fun k => ((selected k).map fun v => chosenSign edges label v k bits).prod).prod
    rw [ih, selectedProduct_list]
    rfl

theorem product_of_chosen_signs (edges : Edges Vertex n) (label : Fin n → Label)
    (place : Site → Vertex) (distinct : Function.Injective place) (choice : Site → Label) (bits : Signs n) :
    (∏ site, chosenSign edges label (place site) (choice site) bits) =
      collectionsProduct edges label (Finset.univ : Finset Label).toList
        (fun key => (choiceFiber place choice key).toList) bits := by
  classical
  have lists (key : Label) :
      (((choiceFiber place choice key).toList).map fun v => chosenSign edges label v key bits).prod =
        ∏ v ∈ choiceFiber place choice key, chosenSign edges label v key bits := by
    rw [← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [collectionsProduct_list]
  simp only [lists, ← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [← Finset.prod_fiberwise Finset.univ choice
    (fun site => chosenSign edges label (place site) (choice site) bits)]
  apply Finset.prod_congr rfl
  intro key _
  unfold choiceFiber
  rw [Finset.prod_image (fun x _ y _ equal => distinct equal)]
  apply Finset.prod_congr rfl
  intro site mem
  rw [(Finset.mem_filter.mp mem).2]

def WholeSelection (chosen block : Label → Finset Vertex) : Prop :=
  ∀ key, chosen key = ∅ ∨ block key ⊆ chosen key

theorem mean_of_chosen_signs_eq_indicator (edges : Edges Vertex n) (label : Fin n → Label)
    (place : Site → Vertex) (distinct : Function.Injective place) (choice : Site → Label)
    (block : Label → Finset Vertex)
    (chosen_inside : ∀ site, place site ∈ block (choice site))
    (endpoints : ∀ e, (edges e).1 ∈ block (label e) ∧ (edges e).2 ∈ block (label e))
    (connected : ∀ key v w, v ∈ block key → w ∈ block key →
      ReachableUsing edges (fun e => label e = key) v w) [Decidable (WholeSelection (choiceFiber place choice) block)] :
    fieldFairMean (fun bits =>
      ∏ site, (chosenSign edges label (place site) (choice site) bits : K)) =
      if WholeSelection (choiceFiber place choice) block then 1 else 0 := by
  classical
  let keys := (Finset.univ : Finset Label).toList
  let chosen := choiceFiber place choice
  let selected (key : Label) := (chosen key).toList
  have labels (e : Fin n) : label e ∈ keys := by simp [keys]
  have nodup (key : Label) : (selected key).Nodup := Finset.nodup_toList _
  have subset (key : Label) (v : Vertex) (inChosen : v ∈ selected key) : v ∈ block key := by
    have finMem : v ∈ chosen key := Finset.mem_toList.mp inChosen
    obtain ⟨site, hSite, rfl⟩ := Finset.mem_image.mp finMem
    rw [← (Finset.mem_filter.mp hSite).2]
    exact chosen_inside site
  have all_endpoints (e : Fin n) : (edges e).1 ∈ (block (label e)).toList ∧
      (edges e).2 ∈ (block (label e)).toList :=
    ⟨Finset.mem_toList.mpr (endpoints e).1, Finset.mem_toList.mpr (endpoints e).2⟩
  have cast_product (bits : Signs n) :
      (∏ site, (chosenSign edges label (place site) (choice site) bits : K)) =
        ((∏ site, chosenSign edges label (place site) (choice site) bits : Rat) : K) :=
    (map_prod (Rat.castHom K) (fun site => chosenSign edges label (place site) (choice site) bits)
      Finset.univ).symm
  simp only [cast_product, product_of_chosen_signs edges label place distinct choice, fieldFairMean_cast]
  change ((fairMean (collectionsProduct edges label keys selected) : Rat) : K) =
    if WholeSelection chosen block then 1 else 0
  by_cases complete : WholeSelection chosen block
  · rw [ite_eq_left complete, complete_selection_mean_one edges label keys (Finset.nodup_toList _)
      labels selected nodup (fun key => (block key).toList) all_endpoints]
    · exact Rat.cast_one
    · intro key
      rcases complete key with empty | whole
      · left
        simp [selected, empty]
      · right
        intro v hv
        exact Finset.mem_toList.mpr (whole (Finset.mem_toList.mp hv))
  · rw [ite_eq_right complete]
    have zero : fairMean (collectionsProduct edges label keys selected) = 0 := by
      by_cases nonzero : fairMean (collectionsProduct edges label keys selected) = 0
      · exact nonzero
      · exfalso
        apply complete
        intro key
        have all_or_empty := nonzero_selection_requires_whole_blocks edges label keys
          (Finset.nodup_toList _) labels selected nodup nonzero key (block key).toList
          (fun v hv => Finset.mem_toList.mpr (subset key v hv))
          (fun v w hv hw => connected key v w (Finset.mem_toList.mp hv) (Finset.mem_toList.mp hw))
        rcases all_or_empty with empty | whole
        · left
          have eq := congrArg List.toFinset empty
          simpa only [selected, Finset.toList_toFinset, List.toFinset_nil] using eq
        · right
          intro v hv
          exact Finset.mem_toList.mp (whole v (Finset.mem_toList.mpr hv))
    rw [zero, Rat.cast_zero]

theorem expand_selected_block_products [DecidableEq Site]
    (edges : Edges Vertex n) (label : Fin n → Label)
    (place : Site → Vertex) (distinct : Function.Injective place)
    (block : Label → Finset Vertex)
    (endpoints : ∀ e, (edges e).1 ∈ block (label e) ∧ (edges e).2 ∈ block (label e))
    (connected : ∀ key v w, v ∈ block key → w ∈ block key →
      ReachableUsing edges (fun e => label e = key) v w)
    (coefficient : Site → Label → K)
    (zero_outside : ∀ site key, place site ∉ block key → coefficient site key = 0)
    [∀ choice : Site → Label,
      Decidable ((∀ site, place site ∈ block (choice site)) ∧ WholeSelection (choiceFiber place choice) block)] :
    fieldFairMean (fun bits =>
      ∏ site, ∑ key, coefficient site key * (chosenSign edges label (place site) key bits : K)) =
      ∑ choice : Site → Label,
        if (∀ site, place site ∈ block (choice site)) ∧ WholeSelection (choiceFiber place choice) block
        then ∏ site, coefficient site (choice site) else 0 := by
  classical
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, fieldFairMean_sum, fieldFairMean_scale]
  apply Finset.sum_congr rfl
  intro choice _
  by_cases inside : ∀ site, place site ∈ block (choice site)
  · rw [mean_of_chosen_signs_eq_indicator edges label place distinct choice block inside endpoints connected]
    by_cases whole : WholeSelection (choiceFiber place choice) block <;> simp [inside, whole]
  · obtain ⟨site, outside⟩ := not_forall.mp inside
    have zero : (∏ s, coefficient s (choice s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ site) (zero_outside site (choice site) outside)
    simp [zero, inside]

end Regroup

#print axioms fieldFairMean_cast
#print axioms product_of_chosen_signs
#print axioms mean_of_chosen_signs_eq_indicator
#print axioms expand_selected_block_products

end CtfLean.BlockSelectionExpansion
