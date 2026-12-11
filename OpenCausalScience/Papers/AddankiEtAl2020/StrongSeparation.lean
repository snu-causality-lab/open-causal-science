module
public import OpenCausalScience.Discovery.SeparatingSystem

/-! # Incidence for strongly separating experiments

Graph-independent incidence used by the constructions associated with
Addanki et al. (ICML 2020), §3.
https://proceedings.mlr.press/v119/addanki20a/addanki20a.pdf
-/

namespace OpenCausalScience.Papers.AddankiEtAl2020.StrongSeparation

open OpenCausalScience.Discovery.SeparatingSystem

@[expose] public section

variable {K n : Nat}

/-- A column marker separates any row from all rows in other classes.
Within a class, equal-weight distinct rows are incomparable. A singleton
class may use its own column. -/
theorem completely_separating_of_marker_classes
    (J : Fin K → Fin n → Bool) (rowClass : Fin n → Nat) (marker : Nat → Fin K)
    (marks : ∀ i j, J (marker (rowClass i)) j = true ↔ rowClass j = rowClass i)
    (sameWeight : ∀ i j, rowClass i = rowClass j →
      weight K (indexSet J i) = weight K (indexSet J j))
    (distinct : ∀ i j, i ≠ j → rowClass i = rowClass j → indexSet J i ≠ indexSet J j) :
    CompletelySeparatingSystem J := by
  rw [completelySeparatingSystem_iff_indexSets_antichain]
  intro i j different
  by_cases same : rowClass i = rowClass j
  · exact not_included_of_weight_eq (sameWeight i j same) (distinct i j different same)
  · intro included
    have onI : indexSet J i (marker (rowClass i)) = true := (marks i i).mpr rfl
    exact same ((marks i j).mp (included _ onI)).symm

def fiveRows : List (List (Fin 4)) := [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3]]

def fiveDesign (experiment : Fin 4) (vertex : Fin 5) : Bool :=
  (fiveRows[vertex.val]?.getD []).contains experiment

/-- Four experiments, five equal-weight rows, and vertex costs `[5,1,1,1,1]`
give the finite incidence and cost in the CGA test. -/
theorem five_vertex_budget_four :
    CompletelySeparatingSystem fiveDesign ∧
    (∀ v : Fin 5, weight 4 (indexSet fiveDesign v) = 2) ∧
    ((List.finRange 5).map (fun v => (if v = 0 then 5 else 1) *
      weight 4 (indexSet fiveDesign v))).sum = 18 := by decide

end
end OpenCausalScience.Papers.AddankiEtAl2020.StrongSeparation
