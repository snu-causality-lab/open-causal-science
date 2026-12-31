module
public import OpenCausalScience.Papers.MokhtarianEtAl2023.CyclicExperimentDesign

/-! # Uncovered paths in Lemma 2

Taking a shortcut to the latest adjacent vertex of a retained path proves
the graph-search step behind the characterization of u-structure entries.
The permitted internal vertices lie in the component of the entry and avoid
neighbors of the source after the first step.
-/

namespace OpenCausalScience.Papers.ClaassenMooij2023.UncoveredPaths

open MokhtarianEtAl2023.CyclicExperimentDesign (DirectedReach)

@[expose] public section

variable {V : Type u}

/-- The list records every vertex after the start, including the endpoint.
Nonconsecutive vertices have no forward edge. With symmetric adjacency
this is the usual uncovered path. -/
inductive UncoveredPath (adj : V → V → Prop) (keep : V → Prop) : V → List V → V → Prop
  | done {a} : keep a → UncoveredPath adj keep a [] a
  | step {a b c tail} :
      keep a → adj a b → UncoveredPath adj keep b tail c →
      a ∉ b :: tail → (∀ v ∈ tail, ¬ adj a v) →
      UncoveredPath adj keep a (b :: tail) c

private theorem mem_keep {adj : V → V → Prop} {keep : V → Prop}
    {a b : V} {tail : List V} (path : UncoveredPath adj keep a tail b) :
    ∀ v ∈ a :: tail, keep v := by
  induction path with
  | done present => simpa using present
  | step present _ _ _ _ ih =>
    intro v mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact present
    · exact ih v rest

private theorem suffix_from_vertex {adj : V → V → Prop} {keep : V → Prop}
    {a b : V} {tail : List V} (path : UncoveredPath adj keep a tail b) {v : V}
    (mem : v ∈ a :: tail) : ∃ suffix, UncoveredPath adj keep v suffix b := by
  induction path with
  | done kept =>
    simp only [List.mem_singleton] at mem
    subst v
    exact ⟨[], .done kept⟩
  | step kept arrow path fresh noChord ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_, .step kept arrow path fresh noChord⟩
    · exact ih rest

private theorem attach_from_any_neighbor {adj : V → V → Prop} {keep : V → Prop}
    {a b x : V} {tail : List V} (path : UncoveredPath adj keep a tail b)
    (kept : keep x) (fresh : x ∉ a :: tail)
    (neighbor : ∃ v ∈ a :: tail, adj x v) :
    ∃ suffix, UncoveredPath adj keep x suffix b := by
  classical
  induction path with
  | done present =>
    obtain ⟨v, mem, edge⟩ := neighbor
    simp only [List.mem_singleton] at mem
    subst v
    exact ⟨_, .step kept edge (.done present) fresh (by simp)⟩
  | @step a d b later present arrow path different noChord ih =>
    by_cases exits : ∃ v ∈ d :: later, adj x v
    · exact ih (fun mem => fresh (List.mem_cons_of_mem _ mem)) exits
    · have first : adj x a := by
        obtain ⟨v, member, edge⟩ := neighbor
        rcases List.mem_cons.mp member with rfl | mem
        · exact edge
        · exact False.elim (exits ⟨v, mem, edge⟩)
      exact ⟨_, .step kept first (.step present arrow path different noChord) fresh
        (fun v mem edge => exits ⟨v, mem, edge⟩)⟩

def RestrictedReach (adj : V → V → Prop) (keep : V → Prop) (a b : V) : Prop :=
  DirectedReach (fun u v => adj u v ∧ keep v) a b

private theorem reach_of_uncovered {adj : V → V → Prop} {keep : V → Prop}
    {a b : V} {tail : List V} (path : UncoveredPath adj keep a tail b) :
    RestrictedReach adj keep a b := by
  induction path with
  | done _ => exact .refl _
  | @step a next b suffix _ edge rest _ _ ih =>
    exact .step ⟨edge, mem_keep rest next (by simp)⟩ ih

theorem restricted_reach_iff_uncovered (adj : V → V → Prop) (keep : V → Prop) {a b : V}
    (start : keep a) :
    RestrictedReach adj keep a b ↔ ∃ tail, UncoveredPath adj keep a tail b := by
  constructor
  · intro reaches
    induction reaches with
    | refl v => exact ⟨[], .done start⟩
    | @step a next b edge _ ih =>
      obtain ⟨tail, path⟩ := ih edge.2
      classical
      by_cases repeated : a ∈ next :: tail
      · exact suffix_from_vertex path repeated
      · exact attach_from_any_neighbor path start repeated ⟨next, by simp, edge.1⟩
  · rintro ⟨tail, path⟩
    exact reach_of_uncovered path

def EntryAllowed (adj : V → V → Prop) (component : V → Prop) (x z y v : V) : Prop :=
  v = z ∨ v = y ∨ (component v ∧ ¬ adj x v)

/-- Graph-search equivalence for a fixed exit parent in Lemma 2.
The component does not contain the entering source. The exit is distinct
from the source and nonadjacent to it. The permitted vertices after the
first arc are the entry, the exit, and component vertices nonadjacent
to the source. -/
theorem reachable_iff_uncovered_through_entry (adj : V → V → Prop) (component : V → Prop)
    {x z y : V} (first : adj x z) (distinctEntry : x ≠ z) (distinctExit : x ≠ y)
    (outside : ¬ component x) (unshieldedExit : ¬ adj x y) :
    RestrictedReach adj (EntryAllowed adj component x z y) z y ↔
      ∃ tail, UncoveredPath adj (fun v => v = x ∨ EntryAllowed adj component x z y v)
        x (z :: tail) y := by
  let allowed := EntryAllowed adj component x z y
  have sourceNotAllowed : ¬ allowed x := by
    rintro (eq | eq | inside)
    · exact distinctEntry eq
    · exact distinctExit eq
    · exact outside inside.1
  constructor
  · intro reach
    obtain ⟨tail, path⟩ := (restricted_reach_iff_uncovered adj allowed (.inl rfl)).mp reach
    have noSource : x ∉ z :: tail := fun mem => sourceNotAllowed (mem_keep path x mem)
    have noEntry : z ∉ tail := by
      cases path with
      | done _ => simp
      | step _ _ _ different _ => exact different
    have noChord : ∀ v ∈ tail, ¬ adj x v := by
      intro v mem
      rcases mem_keep path v (List.mem_cons_of_mem _ mem) with eq | eq | inside
      · subst v
        exact (noEntry mem).elim
      · exact eq.symm ▸ unshieldedExit
      · exact inside.2
    have embed {a b : V} {l : List V} (p : UncoveredPath adj allowed a l b) :
        UncoveredPath adj (fun v => v = x ∨ allowed v) a l b := by
      induction p with
      | done kept => exact .done (.inr kept)
      | step kept edge _ fresh unshielded ih => exact .step (.inr kept) edge ih fresh unshielded
    exact ⟨tail, .step (.inl rfl) first (embed path) noSource noChord⟩
  · rintro ⟨tail, path⟩
    cases path with
    | step _ _ suffix fresh _ =>
      have narrow {a b : V} {l : List V}
          (p : UncoveredPath adj (fun v => v = x ∨ allowed v) a l b)
          (noSource : x ∉ a :: l) : UncoveredPath adj allowed a l b := by
        induction p with
        | @done a kept =>
          rcases kept with rfl | kept
          · exact False.elim (noSource (by simp))
          · exact .done kept
        | @step a next b remaining atA edge _ unique unshielded ih =>
          rcases atA with rfl | kept
          · exact False.elim (noSource (by simp))
          · exact .step kept edge (ih (fun mem => noSource (List.mem_cons_of_mem _ mem)))
              unique unshielded
      exact reach_of_uncovered (narrow suffix fresh)

end

end OpenCausalScience.Papers.ClaassenMooij2023.UncoveredPaths
