import Std

/-! A maximum-cardinality step with one scan of the unnumbered flags
and one scan updating all neighbor counts in the fixed vertex array. -/

namespace CtfLean.MaximumCardinalityStep

variable {n : Nat}

structure Counts (n : Nat) where
  numbered : Vector Bool n
  counts : Vector Nat n

def numbered (state : Counts n) (v : Fin n) : Bool := state.numbered[v.val]
def score (state : Counts n) (v : Fin n) : Nat := state.counts[v.val]

def initial (n : Nat) : Counts n :=
  ⟨Vector.ofFn (fun _ => false), Vector.ofFn (fun _ => 0)⟩

def countSpec (adjacent : Fin n → Fin n → Bool) (picked : List (Fin n)) (state : Counts n) : Prop :=
  (∀ v, numbered state v = true ↔ v ∈ picked) ∧
  (∀ v, score state v = (picked.filter (adjacent v)).length)

theorem initial_spec (adjacent : Fin n → Fin n → Bool) :
    countSpec adjacent [] (initial n) := by
  constructor
  · intro v
    simp [numbered, initial]
  · intro v
    simp [score, initial]

def update (adjacent : Fin n → Fin n → Bool) (state : Counts n) (selected : Fin n) : Counts n :=
  ⟨Vector.ofFn (fun v => numbered state v || decide (v = selected)),
    Vector.ofFn (fun v => score state v + if adjacent v selected then 1 else 0)⟩

theorem update_spec (adjacent : Fin n → Fin n → Bool) {picked : List (Fin n)} {state : Counts n}
    (correct : countSpec adjacent picked state) (selected : Fin n) :
    countSpec adjacent (selected :: picked) (update adjacent state selected) := by
  constructor
  · intro v
    simp only [numbered, update, Vector.getElem_ofFn, Bool.or_eq_true, decide_eq_true_eq]
    change numbered state v = true ∨ v = selected ↔ v ∈ selected :: picked
    rw [correct.1, List.mem_cons]
    exact or_comm
  · intro v
    simp only [score, update, Vector.getElem_ofFn, List.filter_cons]
    change score state v + (if adjacent v selected then 1 else 0) =
      (if adjacent v selected then selected :: picked.filter (adjacent v) else picked.filter (adjacent v)).length
    rw [correct.2]
    cases adjacent v selected <;> simp

/-- The list is scanned once, with the earliest vertex winning a tie. -/
def select (state : Counts n) : List (Fin n) → Option (Fin n)
  | [] => none
  | v :: rest =>
    let later := select state rest
    if numbered state v then later
    else match later with
      | none => some v
      | some other => if score state v < score state other then some other else some v

def selectionSpec (state : Counts n) (pool : List (Fin n)) : Option (Fin n) → Prop
  | none => ∀ u ∈ pool, numbered state u = true
  | some v => v ∈ pool ∧ numbered state v = false ∧
    ∀ u ∈ pool, numbered state u = false → score state u ≤ score state v

theorem select_spec (state : Counts n) (pool : List (Fin n)) :
    selectionSpec state pool (select state pool) := by
  induction pool with
  | nil => exact fun _ present => (List.not_mem_nil present).elim
  | cons v rest ih =>
    cases selected : select state rest with
    | none =>
      have numberedRest : ∀ u ∈ rest, numbered state u = true := by
        simpa only [selected, selectionSpec] using ih
      cases mark : numbered state v with
      | true =>
        simp only [select, selected, mark, ite_true, selectionSpec]
        intro u available
        exact (List.mem_cons.mp available).elim (fun assumes => assumes.symm ▸ mark) (numberedRest u)
      | false =>
        simp only [select, selected, mark, Bool.false_eq_true, ite_false, selectionSpec]
        refine ⟨List.mem_cons_self, trivial, ?_⟩
        intro u available unnumbered
        rcases List.mem_cons.mp available with rfl | old
        · exact Nat.le_refl _
        · have impossible := (numberedRest u old).symm.trans unnumbered
          cases impossible
    | some later =>
      have specs : later ∈ rest ∧ numbered state later = false ∧
          ∀ u ∈ rest, numbered state u = false → score state u ≤ score state later := by
        simpa only [selected, selectionSpec] using ih
      have chosenLater (notBetter : numbered state v = true ∨ score state v ≤ score state later) :
          selectionSpec state (v :: rest) (some later) := by
        refine ⟨List.mem_cons_of_mem _ specs.1, specs.2.1, ?_⟩
        intro u available unnumbered
        rcases List.mem_cons.mp available with rfl | old
        · exact notBetter.elim (fun already => by rw [unnumbered] at already; contradiction) id
        · exact specs.2.2 u old unnumbered
      cases mark : numbered state v with
      | true =>
        simpa only [select, selected, mark, ite_true] using chosenLater (.inl mark)
      | false =>
        by_cases better : score state v < score state later
        · simpa only [select, selected, mark, Bool.false_eq_true, ite_false, ite_eq_left better] using
            chosenLater (.inr (Nat.le_of_lt better))
        · simp only [select, selected, mark, Bool.false_eq_true, ite_false, ite_eq_right better, selectionSpec]
          refine ⟨List.mem_cons_self, trivial, ?_⟩
          intro u available unnumbered
          rcases List.mem_cons.mp available with rfl | old
          · exact Nat.le_refl _
          · exact Nat.le_trans (specs.2.2 u old unnumbered) (Nat.le_of_not_gt better)

theorem selected_vertex_maximizes_numbered_neighbors
    (adjacent : Fin n → Fin n → Bool) {picked : List (Fin n)} {state : Counts n}
    (correct : countSpec adjacent picked state) {v : Fin n}
    (found : select state (List.finRange n) = some v) :
    v ∉ picked ∧ ∀ u, u ∉ picked → (picked.filter (adjacent u)).length ≤ (picked.filter (adjacent v)).length := by
  have checked := select_spec state (List.finRange n)
  rw [found] at checked
  obtain ⟨_, isNew, dominates⟩ := checked
  have notNumbered (u : Fin n) (fresh : u ∉ picked) : numbered state u = false := by
    cases flag : numbered state u with
    | false => rfl
    | true => exact (fresh ((correct.1 u).mp flag)).elim
  refine ⟨fun visited => ?_, ?_⟩
  · have falseTrue := isNew.symm.trans ((correct.1 v).mpr visited)
    cases falseTrue
  · intro u new
    simpa only [correct.2] using dominates u (List.mem_finRange u) (notNumbered u new)

#print axioms initial_spec
#print axioms update_spec
#print axioms select_spec
#print axioms selected_vertex_maximizes_numbered_neighbors

end CtfLean.MaximumCardinalityStep
