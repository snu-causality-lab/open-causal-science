import Std

namespace CtfLean.FiniteLists

universe u

theorem nodup_with_same_members {α : Type u} (entries : List α) :
    ∃ distinct : List α, distinct.Nodup ∧ ∀ entry, entry ∈ distinct ↔ entry ∈ entries := by
  classical
  induction entries with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons head tail ih =>
    obtain ⟨distinct, unique, same⟩ := ih
    by_cases already : head ∈ distinct
    · refine ⟨distinct, unique, ?_⟩
      intro entry
      rw [same entry, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | later)
        · exact (same _).mp already
        · exact later
    · exact ⟨head :: distinct, List.nodup_cons.mpr ⟨already, unique⟩,
        fun entry => by simp only [List.mem_cons, same entry]⟩

/-- Select and order a finite set by decreasing rank, with ties allowed. -/
theorem ranked_selection {Vertex : Type u} (entries : List Vertex)
    (complete : ∀ vertex, vertex ∈ entries) (keep : Vertex → Prop) (rank : Vertex → Nat) :
    ∃ sorted : List Vertex, sorted.Nodup ∧
      sorted.Pairwise (fun earlier later => rank later ≤ rank earlier) ∧
      ∀ vertex, vertex ∈ sorted ↔ keep vertex := by
  classical
  obtain ⟨selected, unique, members⟩ :=
    nodup_with_same_members (entries.filter (fun vertex => decide (keep vertex)))
  let descending (a b : Vertex) : Bool := decide (rank b ≤ rank a)
  let ordered := selected.mergeSort descending
  have sorted : ordered.Pairwise (fun a b => descending a b = true) :=
    List.pairwise_mergeSort (le := descending)
      (fun _ _ _ ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true bc) (of_decide_eq_true ab)))
      (fun a b => by
        rcases Nat.le_total (rank b) (rank a) with ab | ba
        · simp [descending, ab]
        · simp [descending, ba])
      selected
  refine ⟨ordered, (List.mergeSort_perm selected descending).symm.nodup unique,
    sorted.imp (fun h => of_decide_eq_true h), ?_⟩
  intro vertex
  rw [show vertex ∈ ordered ↔ vertex ∈ selected from List.mem_mergeSort,
    members vertex, List.mem_filter]
  simp [complete vertex]

end CtfLean.FiniteLists
