import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.MaximumCardinalityOrder
import Batteries.Tactic.OpenPrivate

/-! Starting maximum-cardinality search at a specified vertex
leaves a different simplicial vertex at the start of its reverse order. -/

namespace CtfLean.PAGSeededMaximumCardinality

open MaximumCardinalityOrder MaximumCardinalityStep MCSBoundaryClique MCSChordlessPaths

open private EarlierClique run_invariants from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.MaximumCardinalityOrder

variable {n : Nat} {adjacent : Fin n → Fin n → Bool}

private theorem run_preserves_suffix (fuel : Nat) (state : Counts n) (picked : List (Fin n)) :
    ∃ front, run adjacent fuel state picked = front ++ picked := by
  induction fuel generalizing state picked with
  | zero => exact ⟨[],rfl⟩
  | succ m ih =>
    cases choose : select state (List.finRange n) with
    | none => exact ⟨[],by simp only [run,choose,List.nil_append]⟩
    | some v =>
      obtain ⟨front,keeps⟩ := ih (update adjacent state v) (v :: picked)
      exact ⟨front ++ [v], by simp only [run,choose,keeps,List.append_assoc,List.singleton_append]⟩

theorem simplicial_vertex_different_from_seed
    (ranked : ColliderFreeRank (fun x y => adjacent x y = true))
    (symm : ∀ {x y}, adjacent x y = true → adjacent y x = true)
    (noLoops : ∀ x, adjacent x x = false) (seed : Fin n) (multiple : 1 < n) :
    ∃ v, v ≠ seed ∧ ∀ x y, x ≠ y →
      adjacent x v = true → adjacent y v = true → adjacent x y = true := by
  have boundary : BoundaryClique adjacent [seed] :=
    boundary_clique_after_choice ranked symm (empty_boundary_clique adjacent)
      (by simp) (by intro u _; simp)
  have earlier : EarlierClique adjacent [seed] := by
    change True ∧ ∀ x ∈ [], ∀ y ∈ [], x ≠ y →
      adjacent seed x = true → adjacent seed y = true → adjacent x y = true
    simp
  let first := update adjacent (initial n) seed
  let output := run adjacent n first [seed]
  obtain ⟨unique,firstClique,completeOrExhausted⟩ :=
    run_invariants ranked symm n first [seed] (update_spec adjacent (initial_spec adjacent) seed)
      boundary earlier (by simp)
  have complete : ∀ v, v ∈ output := by
    rcases completeOrExhausted with complete | exhausted
    · exact complete
    · have maxSize := unique.length_le_of_subset (l₂ := List.finRange n)
        (fun {u} _ => List.mem_finRange u)
      simp only [List.length_finRange] at maxSize
      simp only [List.length_singleton] at exhausted
      omega
  obtain ⟨front,includesSeed⟩ := run_preserves_suffix (adjacent := adjacent) n first [seed]
  cases front with
  | nil =>
    have singleton : output = [seed] := includesSeed
    have contains (v : Fin n) := List.mem_singleton.mp (singleton ▸ complete v)
    let zero : Fin n := ⟨0, by omega⟩
    let one : Fin n := ⟨1, multiple⟩
    have equal : zero = one := (contains zero).trans (contains one).symm
    exact (Nat.zero_ne_one (congrArg Fin.val equal)).elim
  | cons head tail =>
    let rest := tail ++ [seed]
    have describes : output = head :: rest := includesSeed
    have good : (head :: rest).Nodup :=
      describes ▸ (show output.Nodup from unique)
    have simplify : EarlierClique adjacent (head :: rest) :=
      describes ▸ (show EarlierClique adjacent output from firstClique)
    have notHead : head ∉ rest := (List.nodup_cons.mp good).1
    have seedRest : seed ∈ rest := List.mem_append.mpr (.inr (by simp))
    refine ⟨head, fun equal => notHead (equal.symm ▸ seedRest), ?_⟩
    intro x y different xNeighbor yNeighbor
    have xApart : x ≠ head := by intro eq; subst x; simp [noLoops] at xNeighbor
    have yApart : y ≠ head := by intro eq; subst y; simp [noLoops] at yNeighbor
    have activeX : x ∈ rest := (List.mem_cons.mp (describes ▸ complete x)).resolve_left xApart
    have activeY : y ∈ rest := (List.mem_cons.mp (describes ▸ complete y)).resolve_left yApart
    exact simplify.2 x activeX y activeY different (symm xNeighbor) (symm yNeighbor)

#print axioms simplicial_vertex_different_from_seed

end CtfLean.PAGSeededMaximumCardinality
