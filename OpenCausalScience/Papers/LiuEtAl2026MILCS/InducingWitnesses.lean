module
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.InterventionProjection
public import OpenCausalScience.Graph.ColliderAugmentation

/-! Marked inducing paths in Appendix E.5 of Liu et al., arXiv:2612.10686v1.
Restoring edges preserves an inducing path and its two raw marks. Opposing
tails would give directed reachability in both directions. Therefore
separate mark witnesses at the two endpoints combine into a single one.
https://arxiv.org/pdf/2612.10686v1#page=31 -/

namespace OpenCausalScience.Papers.LiuEtAl2026MILCS.InducingWitnesses

open MixedGraph
open InterventionProjection (cutHeads untreated_of_incident_head)
open YvernesEtAl2025.RuleThreeMonotonicity (EdgeSubgraph mutilate keepsMarking)

@[expose] public section

variable {n : Nat}

abbrev IsAncestor (G : MixedGraph n) (u x : Fin n) := G.AncestorOf (· == x) u

abbrev RankStrict (G : MixedGraph n) (rank : Fin n → Nat) :=
  ∀ u v, G.edge u false v true = true → rank u < rank v

/-- The interior vertices occur in order and are colliders ancestral to
one of the original endpoints. -/
inductive Chain (G : MixedGraph n) (x y : Fin n) :
    Fin n → Bool → List (Fin n) → Fin n → Bool → Prop
  | edge {u v a b} : G.edge u a v b = true → Chain G x y u a [] v b
  | cons {u v w a b rest} : G.edge u a v true = true →
      (IsAncestor G v x ∨ IsAncestor G v y) → Chain G x y v true rest w b →
      Chain G x y u a (v :: rest) w b

/-- A vertex-simple inducing path with the indicated raw endpoint marks. -/
def InducingPath (G : MixedGraph n) (x : Fin n) (a : Bool) (y : Fin n) (b : Bool) : Prop :=
  ∃ inside, Chain G x y x a inside y b ∧ (x :: inside ++ [y]).Nodup

theorem ancestor_mono {G H : MixedGraph n} (sub : EdgeSubgraph G H)
    {conditioning : Fin n → Bool} {u : Fin n} (p : G.AncestorOf conditioning u) :
    H.AncestorOf conditioning u := by
  induction p with
  | conditioned seed => exact .conditioned seed
  | parent edge _ ih => exact .parent (sub edge) ih

private theorem chain_mono {G H : MixedGraph n} (sub : EdgeSubgraph G H)
    {u v x y : Fin n} {a b : Bool} {inside : List (Fin n)}
    (p : Chain G x y u a inside v b) : Chain H x y u a inside v b := by
  induction p with
  | edge e => exact .edge (sub e)
  | cons e ancestor _ ih =>
    exact .cons (sub e) (ancestor.elim (fun h => .inl (ancestor_mono sub h))
      (fun h => .inr (ancestor_mono sub h))) ih

theorem inducing_path_mono {G H : MixedGraph n} (sub : EdgeSubgraph G H)
    {x y : Fin n} {a b : Bool} (path : InducingPath G x a y b) : InducingPath H x a y b := by
  obtain ⟨inside, chain, simple⟩ := path
  exact ⟨inside, chain_mono sub chain, simple⟩

theorem inducing_path_before_cut {G : MixedGraph n} {target : Fin n → Bool}
    {x y : Fin n} {a b : Bool} (path : InducingPath (cutHeads G target) x a y b) :
    InducingPath G x a y b :=
  inducing_path_mono (fun {_ _ _ _} edge => (Bool.and_eq_true_iff.mp edge).1) path

theorem rank_le_of_ancestor {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) {u y : Fin n} (path : IsAncestor G u y) : rank u ≤ rank y := by
  induction path with
  | @conditioned v hit =>
      have same : v = y := by simpa using hit
      exact Nat.le_of_eq (congrArg rank same)
  | parent edge _ ih => exact Nat.le_trans (Nat.le_of_lt (strict _ _ edge)) ih

private theorem direct_tail_arrowhead {G : MixedGraph n}
    (noLines : ∀ u v, G.edge u false v false = false) {u v : Fin n} {b : Bool}
    (edge : G.edge u false v b = true) : G.edge u false v true = true := by
  cases b
  · exact (Bool.false_ne_true ((noLines _ _).symm.trans edge)).elim
  · exact edge

theorem ancestor_of_tail_into_collider {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) {x y v : Fin n} (edge : G.edge x false v true = true)
    (ancestor : IsAncestor G v x ∨ IsAncestor G v y) : IsAncestor G x y := by
  rcases ancestor with toX | toY
  · exact (Nat.not_lt_of_ge (rank_le_of_ancestor strict toX) (strict _ _ edge)).elim
  · exact .parent edge toY

theorem ancestor_of_left_tail {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {x y : Fin n} {b : Bool} (path : InducingPath G x false y b) : IsAncestor G x y := by
  obtain ⟨_, p, _⟩ := path
  cases p with
  | edge edge => exact .parent (direct_tail_arrowhead noLines edge) (.conditioned (by simp))
  | cons edge ancestor _ => exact ancestor_of_tail_into_collider strict edge ancestor

private theorem chain_last_edge {G : MixedGraph n} {u v x y : Fin n} {a b : Bool}
    {inside : List (Fin n)} (p : Chain G x y u a inside v b) :
    G.edge u a v b = true ∨
      ∃ z, G.edge z true v b = true ∧ (IsAncestor G z x ∨ IsAncestor G z y) := by
  induction p with
  | edge edge => exact .inl edge
  | cons _ ancestor _ ih =>
    exact ih.elim (fun edge => .inr ⟨_, edge, ancestor⟩) Or.inr

theorem ancestor_of_right_tail {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {x y : Fin n} {a : Bool} (path : InducingPath G x a y false) : IsAncestor G y x := by
  obtain ⟨_, p, _⟩ := path
  rcases chain_last_edge p with direct | ⟨z, edge, ancestor⟩
  · exact .parent (direct_tail_arrowhead noLines ((G.symmetric x a y false).symm.trans direct))
      (.conditioned (by simp))
  · exact ancestor_of_tail_into_collider strict ((G.symmetric z true y false).symm.trans edge)
      ancestor.symm

theorem opposite_ancestors_impossible {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) {x y : Fin n} (different : x ≠ y)
    (forward : IsAncestor G x y) (backward : IsAncestor G y x) : False := by
  cases forward with
  | conditioned same => exact different (by simpa using same)
  | parent edge path =>
      exact (Nat.not_lt_of_ge
        (Nat.le_trans (rank_le_of_ancestor strict path) (rank_le_of_ancestor strict backward))
        (strict _ _ edge))

/-- Endpoint-separate warrants combine whenever the witness class
excludes opposing tails, even on different witnesses. -/
theorem combine_endpoint_marks {W : Bool → Bool → Prop}
    (opposite : ∀ {a b}, W false a → W b false → False)
    {a b : Bool} (left : ∃ c, W a c) (right : ∃ d, W d b) : W a b := by
  obtain ⟨c, left⟩ := left
  obtain ⟨d, right⟩ := right
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact left | exact right | exact (opposite left right).elim |
      exact (opposite right left).elim | exact (opposite left left).elim |
      exact (opposite right right).elim

theorem joint_inducing_marks {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {x y : Fin n} (different : x ≠ y) {a b : Bool} (left : ∃ c, InducingPath G x a y c)
    (right : ∃ d, InducingPath G x d y b) : InducingPath G x a y b :=
  combine_endpoint_marks (W := fun p q => InducingPath G x p y q)
    (fun l r => opposite_ancestors_impossible strict different
    (ancestor_of_left_tail strict noLines l) (ancestor_of_right_tail strict noLines r)) left right

theorem joint_direct_marks {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {x y : Fin n} {a b : Bool} (left : ∃ c, G.edge x a y c = true)
    (right : ∃ d, G.edge x d y b = true) : G.edge x a y b = true :=
  combine_endpoint_marks (W := fun p q => G.edge x p y q = true)
    (fun l r => Nat.not_lt_of_ge
    (Nat.le_of_lt (strict _ _ (direct_tail_arrowhead noLines l)))
    (strict _ _ (direct_tail_arrowhead noLines ((G.symmetric _ _ _ _).symm.trans r)))) left right

/-- Keep any path whose endpoints and collider ancestors are relevant to
the augmentation in question. -/
theorem InducingPath.to_colliderWalk {G : MixedGraph n} {A : Fin n → Bool}
    {x y : Fin n} {a b : Bool} (path : InducingPath G x a y b)
    (left : A x = true) (right : A y = true)
    (ancestorRelevant : ∀ v, IsAncestor G v x ∨ IsAncestor G v y → A v = true) :
    G.ColliderWalk A (x, a) (y, b) := by
  obtain ⟨_, chain, _⟩ := path
  have aux {u v : Fin n} {p q : Bool} {inside : List (Fin n)}
      (part : Chain G x y u p inside v q) (first : A u = true)
      (last : A v = true) : G.ColliderWalk A (u, p) (v, q) := by
    induction part with
    | edge edge => exact .single first last edge
    | cons edge ancestor _ tail =>
      have middle := ancestorRelevant _ ancestor
      exact .join (.single first middle edge) (tail middle last)
  exact aux chain left right


theorem cut_edge_subgraph (G : MixedGraph n) (target : Fin n → Bool) :
    EdgeSubgraph (cutHeads G target) G :=
  fun {_ _ _ _} edge => (Bool.and_eq_true_iff.mp edge).1

theorem edge_preserved_at_untreated_pair {G : MixedGraph n} {target : Fin n → Bool}
    {x y : Fin n} {a b : Bool} (freeX : target x = false) (freeY : target y = false)
    (edge : G.edge x a y b = true) : (cutHeads G target).edge x a y b = true := by
  cases a <;> cases b <;> simp [cutHeads, mutilate, keepsMarking, freeX, freeY, edge]

theorem cut_rank_strict {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (target : Fin n → Bool) : RankStrict (cutHeads G target) rank :=
  fun u v h => strict u v (cut_edge_subgraph G target h)

theorem cut_has_no_lines {G : MixedGraph n} {target : Fin n → Bool}
    (noLines : ∀ u v, G.edge u false v false = false) :
    ∀ u v, (cutHeads G target).edge u false v false = false := by
  intro u v
  exact Bool.eq_false_iff.mpr (fun e =>
    Bool.false_ne_true ((noLines u v).symm.trans (cut_edge_subgraph G target e)))

/-- A head on the end of a cut inducing path proves that endpoint was
untreated, even when the other endpoint is not a direct neighbor. -/
theorem untreated_at_last_head {G : MixedGraph n} {target : Fin n → Bool}
    {x y : Fin n} {a : Bool} (path : InducingPath (cutHeads G target) x a y true) :
    target y = false := by
  obtain ⟨_, chain, _⟩ := path
  rcases chain_last_edge chain with direct | ⟨u, edge, _⟩
  · exact untreated_of_incident_head (((cutHeads G target).symmetric x a y true).symm.trans direct)
  · exact untreated_of_incident_head (((cutHeads G target).symmetric u true y true).symm.trans edge)

/-- Appendix E.5, arrowhead case. A regime arrowhead means that the
endpoint is not a regime ancestor of the opposite endpoint. It
therefore enters every raw inducing witness in that regime. -/
theorem regime_head_lifts_to_inducing_path {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {target : Fin n → Bool} {x y : Fin n}
    (nonancestor : ¬ IsAncestor (cutHeads G target) x y)
    {a b : Bool} (path : InducingPath (cutHeads G target) x a y b) :
    InducingPath G x true y b := by
  cases a
  · exact (nonancestor (ancestor_of_left_tail (cut_rank_strict strict target)
      (cut_has_no_lines noLines) path)).elim
  · exact inducing_path_before_cut path

/-- A regime head also has a direct witness if the original ADMG has an
edge between the endpoints. An original outgoing
arrow would either persist or oppose ancestry from the cut path. -/
theorem regime_head_lifts_to_direct_edge {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {target : Fin n → Bool} {x y : Fin n} (different : x ≠ y)
    (nonancestor : ¬ IsAncestor (cutHeads G target) x y)
    {p q : Bool} (path : InducingPath (cutHeads G target) x p y q)
    {a b : Bool} (original : G.edge x a y b = true) : ∃ c, G.edge x true y c = true := by
  cases a with
  | true => exact ⟨b, original⟩
  | false =>
    have arrow := direct_tail_arrowhead noLines original
    cases freeY : target y with
    | false =>
      have intact : (cutHeads G target).edge x false y true = true := by
        simp [cutHeads, mutilate, keepsMarking, freeY, arrow]
      exact (nonancestor (.parent intact (.conditioned (by simp)))).elim
    | true =>
      cases q with
      | true =>
        rw [untreated_at_last_head path] at freeY
        contradiction
      | false =>
        have yToX := ancestor_of_right_tail strict noLines (inducing_path_before_cut path)
        exact (opposite_ancestors_impossible strict different
          (.parent arrow (.conditioned (by simp))) yToX).elim


/-- The witness definition used before the propagation of Appendix G.
At an original adjacency the witness is direct, even if inducing paths
also exist between the same endpoints. -/
def RetainedWitness (G : MixedGraph n) (x y : Fin n) (p q : Bool) : Prop :=
  if (G.edge x false y true || G.edge x true y false ||
      G.edge x true y true || G.edge x false y false) = true then G.edge x p y q = true
  else InducingPath G x p y q

/-- Theorem 4's merging step. No endpoint needs a definite mark.
If Phase I supplies a witness per definite endpoint, one compatible
witness realizes both endpoint constraints simultaneously. -/
theorem retained_marks_jointly_realized {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {x y : Fin n} (different : x ≠ y) {left right : Option Bool}
    (adjacency : ∃ a b, RetainedWitness G x y a b)
    (leftWitness : ∀ a, left = some a → ∃ b, RetainedWitness G x y a b)
    (rightWitness : ∀ b, right = some b → ∃ a, RetainedWitness G x y a b) :
    ∃ a b, RetainedWitness G x y a b ∧
      (∀ v, left = some v → v = a) ∧ (∀ v, right = some v → v = b) := by
  classical
  cases left with
  | none =>
    cases right with
    | none =>
      obtain ⟨a, b, w⟩ := adjacency
      exact ⟨a, b, w, by simp, by simp⟩
    | some b =>
      obtain ⟨a, w⟩ := rightWitness b rfl
      exact ⟨a, b, w, by simp, by simp_all⟩
  | some a =>
    cases right with
    | none =>
      obtain ⟨b, w⟩ := leftWitness a rfl
      exact ⟨a, b, w, by simp_all, by simp⟩
    | some b =>
      have l := leftWitness a rfl
      have r := rightWitness b rfl
      refine ⟨a, b, ?_, by simp_all, by simp_all⟩
      by_cases direct : (G.edge x false y true || G.edge x true y false ||
        G.edge x true y true || G.edge x false y false) = true
      · simp only [RetainedWitness, ite_eq_left direct] at l r ⊢
        exact joint_direct_marks strict noLines l r
      · simp only [RetainedWitness, ite_eq_right direct] at l r ⊢
        exact joint_inducing_marks strict noLines different l r

end

end OpenCausalScience.Papers.LiuEtAl2026MILCS.InducingWitnesses
