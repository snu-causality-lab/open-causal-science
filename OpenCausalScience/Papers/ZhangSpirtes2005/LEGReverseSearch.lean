module
public import Std

/-! # Reverse search on class LEGs

CGA's class-level LEG iterator uses the root-decreasing legitimate
reversals of Zhang and Spirtes (2005), Theorem 2, to define its parent
function. The finite traversal argument below uses that parent function
and proves the coverage and uniqueness of its reverse search. Source:
https://www.cmu.edu/dietrich/philosophy/docs/spirtes/uai05.pdf
-/

namespace OpenCausalScience.Papers.ZhangSpirtes2005.LEGReverseSearch

@[expose] public section

/-- State space for the traversal. In the LEG application the states are
members of one class with a common skeleton and common bidirected edges.
Each nonroot state must have a parent, and the parent removes one edge
direction disagreement with the root. -/
structure ParentTree (α : Type) where
  states : List α
  nodup : states.Nodup
  complete : ∀ v, v ∈ states
  root : α
  parent : α → Option α
  rank : α → Nat
  rank_zero : ∀ v, rank v = 0 ↔ v = root
  parent_exists : ∀ v, v ≠ root → (parent v).isSome = true
  parent_rank : ∀ {v p}, parent v = some p → rank v = rank p + 1

variable {α : Type} [DecidableEq α]

def ParentTree.children (T : ParentTree α) (v : α) : List α :=
  T.states.filter fun w => decide (T.parent w = some v)

/-- Bounded preorder of the unique parent tree. The C implementation
generates children by candidate reversals and tests their parent edge. -/
def ParentTree.preorder (T : ParentTree α) (v : α) : Nat → List α
  | 0 => [v]
  | fuel + 1 => v :: (T.children v).flatMap (fun w => T.preorder w fuel)

def ParentTree.ancestor (T : ParentTree α) (v : α) : Nat → Option α
  | 0 => some v
  | k + 1 => (T.ancestor v k).bind T.parent

theorem ParentTree.mem_children (T : ParentTree α) {v w : α} :
    w ∈ T.children v ↔ T.parent w = some v := by
  simp [children, T.complete]

omit [DecidableEq α] in
private theorem ParentTree.rank_of_ancestor (T : ParentTree α) {v a : α} {k : Nat}
    (h : T.ancestor v k = some a) : T.rank v = T.rank a + k := by
  induction k generalizing a with
  | zero =>
      have e : v = a := Option.some.inj h
      simp [e]
  | succ k ih =>
      cases step : T.ancestor v k with
      | none => simp [ancestor, step] at h
      | some w =>
          have next : T.parent w = some a := by simpa [ancestor, step] using h
          have first := ih step
          have second := T.parent_rank next
          omega

/-- The depth bound retains exactly the states with an ancestor at the
given vertex within that bound. -/
theorem ParentTree.mem_preorder (T : ParentTree α) {v a : α} {fuel : Nat} :
    v ∈ T.preorder a fuel ↔ ∃ k ≤ fuel, T.ancestor v k = some a := by
  induction fuel generalizing a with
  | zero =>
      simp [preorder, ancestor]
  | succ fuel ih =>
      simp only [preorder, List.mem_cons, List.mem_flatMap, T.mem_children]
      constructor
      · rintro (heq | ⟨w, hparent, hsub⟩)
        · subst a
          exact ⟨0, Nat.zero_le _, rfl⟩
        · obtain ⟨k, hk, hanc⟩ := ih.mp hsub
          exact ⟨k + 1, Nat.succ_le_succ hk, by simpa [ancestor, hanc] using hparent⟩
      · rintro ⟨k, hk, hanc⟩
        cases k with
        | zero => exact .inl (Option.some.inj hanc)
        | succ k =>
            cases hstep : T.ancestor v k with
            | none => simp [ancestor, hstep] at hanc
            | some w =>
                refine .inr ⟨w, ?_, ih.mpr ⟨k, Nat.le_of_succ_le_succ hk, hstep⟩⟩
                simpa [ancestor, hstep] using hanc

omit [DecidableEq α] in
private theorem nodup_flatMap {xs : List α} (distinct : xs.Nodup) (f : α → List α)
    (each : ∀ x ∈ xs, (f x).Nodup)
    (separate : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at distinct
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨each x (by simp), ih distinct.2 ?_ ?_, ?_⟩
      · exact fun y mem => each y (List.mem_cons_of_mem _ mem)
      · exact fun y memY w memW => separate y (List.mem_cons_of_mem _ memY)
          w (List.mem_cons_of_mem _ memW)
      · intro a inFirst b inRest same
        subst b
        obtain ⟨y, hy, ha⟩ := List.mem_flatMap.mp inRest
        have ne : x ≠ y := by
          intro xy
          subst y
          exact distinct.1 hy
        exact separate x (by simp) y (List.mem_cons_of_mem _ hy) ne a inFirst ha

/-- Every retained branch occurs once. Distinct children at the same
depth cannot share a descendant, since iterating the parent is a function. -/
theorem ParentTree.preorder_nodup (T : ParentTree α) (a : α) (fuel : Nat) :
    (T.preorder a fuel).Nodup := by
  induction fuel generalizing a with
  | zero => simp [preorder]
  | succ fuel ih =>
      simp only [preorder, List.nodup_cons]
      constructor
      · intro mem
        obtain ⟨w, child, below⟩ := List.mem_flatMap.mp mem
        obtain ⟨k, _, hanc⟩ := T.mem_preorder.mp below
        have upper := T.parent_rank (T.mem_children.mp child)
        have lower := T.rank_of_ancestor hanc
        omega
      · have distinct : (T.children a).Nodup := by
          unfold children
          exact T.nodup.sublist List.filter_sublist
        apply nodup_flatMap distinct
        · exact fun w _ => ih w
        · intro w hw u hu different x hleft hright
          obtain ⟨i, _, left⟩ := T.mem_preorder.mp hleft
          obtain ⟨j, _, right⟩ := T.mem_preorder.mp hright
          have wRank := T.parent_rank (T.mem_children.mp hw)
          have uRank := T.parent_rank (T.mem_children.mp hu)
          have leftRank := T.rank_of_ancestor left
          have rightRank := T.rank_of_ancestor right
          have sameDepth : i = j := by omega
          subst j
          exact different (Option.some.inj (left.symm.trans right))

omit [DecidableEq α] in
private theorem ParentTree.ancestor_after_parent (T : ParentTree α) {v p : α}
    (hp : T.parent v = some p) (k : Nat) :
    T.ancestor v (k + 1) = T.ancestor p k := by
  induction k with
  | zero => simpa [ancestor] using hp
  | succ k ih =>
      change (T.ancestor v (k + 1)).bind T.parent =
        (T.ancestor p k).bind T.parent
      rw [ih]

omit [DecidableEq α] in
theorem ParentTree.ancestor_at_rank (T : ParentTree α) (v : α) :
    T.ancestor v (T.rank v) = some T.root := by
  suffices all : ∀ k w, T.rank w = k → T.ancestor w k = some T.root by
    exact all _ _ rfl
  intro k
  induction k with
  | zero =>
      intro w rank
      simp [ancestor, (T.rank_zero w).mp rank]
  | succ k ih =>
      intro w rank
      have nonRoot : w ≠ T.root := by
        intro same
        have zero := (T.rank_zero w).mpr same
        omega
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_exists w nonRoot)
      have rankP : T.rank p = k := by
        have relation := T.parent_rank hp
        omega
      rw [T.ancestor_after_parent hp k]
      exact ih p rankP

/-- A depth bound at least as large as every state's rank enumerates
every state exactly once. -/
theorem ParentTree.preorder_complete (T : ParentTree α) {fuel : Nat}
    (bound : ∀ v, T.rank v ≤ fuel) :
    (T.preorder T.root fuel).Nodup ∧ ∀ v, v ∈ T.preorder T.root fuel :=
  ⟨T.preorder_nodup T.root fuel, fun v =>
    T.mem_preorder.mpr ⟨T.rank v, bound v, T.ancestor_at_rank v⟩⟩

end

@[expose] public section

variable {m : Nat}

/-- Only directed edges are indexed. The skeleton and bidirected edges
are unchanged by all candidate moves. -/
abbrev Directions (m : Nat) := Fin m → Bool

def disagreement (root current : Directions m) : Nat :=
  (List.finRange m).countP (fun edge => decide (current edge ≠ root edge))

def flip (current : Directions m) (edge : Fin m) : Directions m :=
  fun e => if e = edge then !current e else current e

theorem disagreement_le (root current : Directions m) :
    disagreement root current ≤ m := by
  calc
    disagreement root current ≤ (List.finRange m).length := List.countP_le_length
    _ = m := List.length_finRange

theorem disagreement_eq_zero (root current : Directions m) :
    disagreement root current = 0 ↔ current = root := by
  simp only [disagreement, List.countP_eq_zero, List.mem_finRange, true_implies,
    decide_eq_true_eq, Decidable.not_not]
  exact ⟨funext, fun h i => congrFun h i⟩

theorem flip_flip (current : Directions m) (edge : Fin m) :
    flip (flip current edge) edge = current := by
  funext coordinate
  by_cases same : coordinate = edge <;> simp [flip, same]

private theorem count_disagreement_flip (root current : Directions m) (edge : Fin m)
    (different : current edge ≠ root edge) {edges : List (Fin m)}
    (distinct : edges.Nodup) (present : edge ∈ edges) :
    edges.countP (fun i => decide (current i ≠ root i)) =
      edges.countP (fun i => decide (flip current edge i ≠ root i)) + 1 := by
  induction edges with
  | nil => simp at present
  | cons head tail ih =>
      rw [List.nodup_cons] at distinct
      by_cases same : head = edge
      · subst head
        have other : (!current edge) = root edge := by
          cases a : current edge <;> cases b : root edge <;> simp_all
        have tailUnchanged : tail.countP (fun i => decide (current i ≠ root i)) =
            tail.countP (fun i => decide (flip current edge i ≠ root i)) := by
          apply List.countP_congr
          intro i mem
          have ne : i ≠ edge := by
            intro equal
            exact distinct.1 (equal ▸ mem)
          simp [flip, ne]
        rw [List.countP_cons, List.countP_cons, tailUnchanged]
        simp [flip, different, other]
      · have inTail := (List.mem_cons.mp present).resolve_left (Ne.symm same)
        rw [List.countP_cons, List.countP_cons, ih distinct.2 inTail]
        simp only [flip, ite_eq_right same]
        omega

theorem disagreement_flip (root current : Directions m) (edge : Fin m)
    (different : current edge ≠ root edge) :
    disagreement root current = disagreement root (flip current edge) + 1 :=
  count_disagreement_flip root current edge different (List.nodup_finRange m)
    (List.mem_finRange edge)

/-- This is the ordered candidate test for the reverse-search parent.
The caller supplies the local legitimate reversal test. -/
def firstParentEdge (legal : Directions m → Fin m → Bool)
    (root current : Directions m) : Option (Fin m) :=
  (List.finRange m).find? (fun i => decide (current i ≠ root i) && legal current i)

theorem first_parent_edge_decreases (legal : Directions m → Fin m → Bool)
    {root current : Directions m} {edge : Fin m}
    (selected : firstParentEdge legal root current = some edge) :
    legal current edge = true ∧
      disagreement root current = disagreement root (flip current edge) + 1 := by
  unfold firstParentEdge at selected
  have test := List.find?_some
    (p := fun i => decide (current i ≠ root i) && legal current i) selected
  obtain ⟨different, valid⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨valid, disagreement_flip root current edge (of_decide_eq_true different)⟩

theorem first_parent_edge_exists (legal : Directions m → Fin m → Bool)
    {root current : Directions m}
    (available : ∃ edge, current edge ≠ root edge ∧ legal current edge = true) :
    (firstParentEdge legal root current).isSome = true := by
  obtain ⟨edge, different, valid⟩ := available
  exact List.find?_isSome.mpr ⟨edge, List.mem_finRange edge, by simp [different, valid]⟩

def orientationParent (legal : Directions m → Fin m → Bool)
    (root current : Directions m) : Option (Directions m) :=
  (firstParentEdge legal root current).map (flip current)

/-- Scanning reversals from a parent and retaining a child only when its
selected parent edge is that same reversal traverses exactly the inverse
of the parent map. -/
theorem orientation_parent_iff_child (legal : Directions m → Fin m → Bool)
    (symmetric : ∀ current edge, legal current edge = true →
      legal (flip current edge) edge = true)
    (root current child : Directions m) :
    orientationParent legal root child = some current ↔
      ∃ edge, child = flip current edge ∧ legal current edge = true ∧
        firstParentEdge legal root child = some edge := by
  constructor
  · intro parent
    unfold orientationParent at parent
    cases edgeIs : firstParentEdge legal root child with
    | none => simp [edgeIs] at parent
    | some edge =>
        have equal : flip child edge = current := by simpa [edgeIs] using parent
        have good := (first_parent_edge_decreases legal edgeIs).1
        refine ⟨edge, ?_, ?_, rfl⟩
        · rw [← equal, flip_flip]
        · rw [← equal]
          exact symmetric child edge good
  · rintro ⟨edge, equal, _, chosen⟩
    rw [orientationParent, chosen, Option.map_some, equal, flip_flip]

/-- Distinct candidate indices cannot generate the same child. -/
theorem flip_injective (current : Directions m) {e f : Fin m}
    (equal : flip current e = flip current f) : e = f := by
  by_cases same : e = f
  · exact same
  · have atEdge := congrFun equal e
    cases mark : current e <;> simp [flip, same, mark] at atEdge

end
end OpenCausalScience.Papers.ZhangSpirtes2005.LEGReverseSearch
