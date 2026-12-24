import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.MaximumCardinalityStep
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.MCSBoundaryClique

/-! Iterate the checked maximum-cardinality selector. The reverse list
of choices is a perfect elimination order whenever a collider-free
orientation rank exists. -/

namespace CtfLean.MaximumCardinalityOrder

open MaximumCardinalityStep MCSChordlessPaths MCSBoundaryClique

variable {n : Nat}

def run (adjacent : Fin n → Fin n → Bool) :
    Nat → Counts n → List (Fin n) → List (Fin n)
  | 0, _, picked => picked
  | fuel + 1, state, picked =>
    match select state (List.finRange n) with
    | none => picked
    | some v => run adjacent fuel (update adjacent state v) (v :: picked)

def perfectOrder (adjacent : Fin n → Fin n → Bool) : List (Fin n) :=
  run adjacent n (initial n) []

def eliminationRank (adjacent : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  (perfectOrder adjacent).idxOf v

private def EarlierClique (adjacent : Fin n → Fin n → Bool) : List (Fin n) → Prop
  | [] => True
  | v :: prior =>
    EarlierClique adjacent prior ∧
      ∀ x ∈ prior, ∀ y ∈ prior, x ≠ y →
        adjacent v x = true → adjacent v y = true → adjacent x y = true

private theorem run_invariants {adjacent : Fin n → Fin n → Bool}
    (ranked : ColliderFreeRank (fun x y => adjacent x y = true))
    (symm : ∀ {x y}, adjacent x y = true → adjacent y x = true)
    (fuel : Nat) (state : Counts n) (picked : List (Fin n))
    (counts : countSpec adjacent picked state)
    (boundary : BoundaryClique adjacent picked)
    (earlier : EarlierClique adjacent picked)
    (unique : picked.Nodup) :
    let output := run adjacent fuel state picked
    output.Nodup ∧ EarlierClique adjacent output ∧
      ((∀ v, v ∈ output) ∨ fuel + picked.length ≤ output.length) := by
  induction fuel generalizing state picked with
  | zero => exact ⟨unique, earlier, Or.inr (by simp [run])⟩
  | succ needed ih =>
    cases chosen : select state (List.finRange n) with
    | none =>
      have checked := select_spec state (List.finRange n)
      rw [chosen] at checked
      have covers (v : Fin n) : v ∈ picked := (counts.1 v).mp (checked v (List.mem_finRange v))
      exact ⟨by simpa only [run, chosen], by simpa only [run, chosen], Or.inl (by simpa only [run, chosen])⟩
    | some v =>
      obtain ⟨fresh, maximum⟩ := selected_vertex_maximizes_numbered_neighbors adjacent counts chosen
      have continues : BoundaryClique adjacent (v :: picked) :=
        boundary_clique_after_choice ranked symm boundary fresh maximum
      have valid : EarlierClique adjacent (v :: picked) := by
        refine ⟨earlier, ?_⟩
        intro x earlierX y earlierY different fromX fromY
        exact previously_numbered_neighbors_are_clique boundary fresh earlierX earlierY different fromX fromY
      obtain ⟨outUnique, outEarlier, countOrFinished⟩ :=
        ih (update adjacent state v) (v :: picked) (update_spec adjacent counts v) continues valid
          (List.nodup_cons.mpr ⟨fresh, unique⟩)
      simp only [run, chosen]
      refine ⟨outUnique, outEarlier, countOrFinished.imp_right ?_⟩
      simp only [List.length_cons]
      omega

private theorem order_invariants {adjacent : Fin n → Fin n → Bool}
    (ranked : ColliderFreeRank (fun x y => adjacent x y = true))
    (symm : ∀ {x y}, adjacent x y = true → adjacent y x = true) :
    (perfectOrder adjacent).Nodup ∧ EarlierClique adjacent (perfectOrder adjacent) ∧
      ∀ v, v ∈ perfectOrder adjacent := by
  obtain ⟨unique, earlier, completeOrLength⟩ :=
    run_invariants ranked symm n (initial n) [] (initial_spec adjacent)
      (empty_boundary_clique adjacent) trivial List.nodup_nil
  refine ⟨unique, earlier, ?_⟩
  rcases completeOrLength with complete | atLeast
  · exact complete
  · intro v
    by_cases present : v ∈ perfectOrder adjacent
    · exact present
    have plusOne : (v :: perfectOrder adjacent).Nodup := List.nodup_cons.mpr ⟨present, unique⟩
    have bounded := plusOne.length_le_of_subset (l₂ := List.finRange n) (fun {x} _ => List.mem_finRange x)
    simp only [List.length_cons, List.length_finRange] at bounded
    change n + 0 ≤ (perfectOrder adjacent).length at atLeast
    omega

private theorem idxOf_later_in_cons {v x : Fin n} {prior : List (Fin n)} (different : x ≠ v) :
    (v :: prior).idxOf x = prior.idxOf x + 1 := by
  rw [List.idxOf_cons]
  have neq : (v == x) = false := by
    cases same : (v == x) with
    | false => rfl
    | true => exact (different (eq_of_beq same).symm).elim
  simp only [neq, Bool.false_eq_true, ite_false]

private theorem adjacent_of_ordered_neighbors {adjacent : Fin n → Fin n → Bool} {picked : List (Fin n)}
    (earlier : EarlierClique adjacent picked) {x y z : Fin n}
    (includedX : x ∈ picked) (includedY : y ∈ picked) (includedZ : z ∈ picked)
    (different : x ≠ z) (edgeX : adjacent y x = true) (edgeZ : adjacent y z = true)
    (laterX : picked.idxOf y < picked.idxOf x) (laterZ : picked.idxOf y < picked.idxOf z) :
    adjacent x z = true := by
  induction picked with
  | nil => exact (List.not_mem_nil includedY).elim
  | cons v prior ih =>
    have xNotHead : x ≠ v := by
      intro equal
      subst x
      rw [List.idxOf_cons_self] at laterX
      exact (Nat.not_lt_zero _ laterX).elim
    have zNotHead : z ≠ v := by
      intro equal
      subst z
      rw [List.idxOf_cons_self] at laterZ
      exact (Nat.not_lt_zero _ laterZ).elim
    have foundX := (List.mem_cons.mp includedX).resolve_left xNotHead
    have foundZ := (List.mem_cons.mp includedZ).resolve_left zNotHead
    by_cases yNotHead : y = v
    · subst y
      exact earlier.2 x foundX z foundZ different edgeX edgeZ
    · have foundY := (List.mem_cons.mp includedY).resolve_left yNotHead
      have orderX : prior.idxOf y < prior.idxOf x := by
        simpa only [idxOf_later_in_cons yNotHead, idxOf_later_in_cons xNotHead, Nat.add_lt_add_iff_right] using laterX
      have orderZ : prior.idxOf y < prior.idxOf z := by
        simpa only [idxOf_later_in_cons yNotHead, idxOf_later_in_cons zNotHead, Nat.add_lt_add_iff_right] using laterZ
      exact ih earlier.1 foundX foundY foundZ orderX orderZ

theorem maximum_cardinality_is_perfect {adjacent : Fin n → Fin n → Bool}
    (ranked : ColliderFreeRank (fun x y => adjacent x y = true))
    (symm : ∀ {x y}, adjacent x y = true → adjacent y x = true) :
    Function.Injective (eliminationRank adjacent) ∧
      ∀ {x y z}, x ≠ z → adjacent x y = true → adjacent z y = true →
        eliminationRank adjacent y < eliminationRank adjacent x →
        eliminationRank adjacent y < eliminationRank adjacent z → adjacent x z = true := by
  obtain ⟨_, earlier, complete⟩ := order_invariants ranked symm
  constructor
  · intro x y equal
    have left := List.getElem_idxOf (List.idxOf_lt_length_of_mem (complete x))
    have right := List.getElem_idxOf (List.idxOf_lt_length_of_mem (complete y))
    change (perfectOrder adjacent).idxOf x = (perfectOrder adjacent).idxOf y at equal
    have same : (perfectOrder adjacent)[(perfectOrder adjacent).idxOf y]'(List.idxOf_lt_length_of_mem (complete y)) = x := by
      simpa only [equal] using left
    exact same.symm.trans right
  · intro x y z different edgeX edgeZ lessX lessZ
    exact adjacent_of_ordered_neighbors earlier (complete x) (complete y) (complete z)
      different (symm edgeX) (symm edgeZ) lessX lessZ

#print axioms maximum_cardinality_is_perfect

end CtfLean.MaximumCardinalityOrder
