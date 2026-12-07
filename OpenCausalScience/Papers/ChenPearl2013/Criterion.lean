module
public import OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery

/-! # Resilient paths, drains and the drainage graph

Chen and Pearl (2013), "A simple criterion for controlling selection bias",
AISTATS 2013, PMLR 31:170–177, <https://proceedings.mlr.press/v31/chen13b.html>.

* Definition 3 (p. 172): resilient paths of Types 1–3 for `S`.
* Definitions 4–5 (p. 173): generalized resilient paths for a node `Z`,
  and non-resilient sets.
* Definition 6 (p. 173): drains and the drainage graph `Ĝ`.
* Theorem 2 (p. 173): the test `(X ⊥ Y | S, C, Z)_Ĝ` for an observable,
  non-resilient `Z ⊆ An(C ∪ S)`.
* Appendix, Theorem 4, Equation 1 (p. 174): the recursive criterion of
  Bareinboim and Pearl (2012), with `Z^S = (Z₁, …, Zₙ, S)`.

A path is a duplicate-free vertex list whose consecutive vertices are
adjacent. A path is not blocked by `W` when each collider is in `An(W)`
and each other interior vertex is outside `W`; this is the rule of
Definition 4 in Pearl and Paz (2014). The paper's figures omit the edge
`X → Y` from every drainage graph (Figures 6, 7(b), 8(b), 9(b), 9(d)), and
`DrainageEdge` omits it as well. In Figure 8(a) the only directed path from
the drain collider `W₁` to `S` passes through `X → Y`, so the literal wording
of Definition 6 would add that edge.

`pathsBetween` enumerates the simple paths, and `mem_pathsBetween` proves
that it lists exactly the paths. The Boolean tests are therefore exact
for the path definitions. Separation tests use `DAG.dSeparated`, whose
answers are the shared simple active-path relation (`DConnected`).
-/

namespace OpenCausalScience.Papers.ChenPearl2013.Criterion

open OpenCausalScience
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.JungEtAl2024.StageGraph (DSeparatedBy mem_conditioningAncestors)
open OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery
  (activated_of_mem_conditioningAncestors dSeparated_true_iff_dSeparatedBy)

@[expose] public section

variable {n : Nat}

/-! ## Paths and blocking -/

/-- Adjacency in the skeleton. -/
def adjacent (G : DAG n) (u v : Fin n) : Bool := G.edge u v || G.edge v u

/-- Consecutive vertices are adjacent. -/
def linked (G : DAG n) : List (Fin n) → Bool
  | u :: v :: rest => adjacent G u v && linked G (v :: rest)
  | _ => true

/-- A simple path from `a` to `b`. The one-vertex list is the trivial path. -/
def IsPath (G : DAG n) (a b : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some a ∧ p.getLast? = some b ∧ p.Nodup ∧ linked G p = true

/-- Membership in `An(W)`, the vertices with a possibly empty directed path into `W`. -/
def inAncestors (G : DAG n) (W : List (Fin n)) (v : Fin n) : Bool :=
  (G.conditioningAncestors W).contains v

theorem inAncestors_iff (G : DAG n) (W : List (Fin n)) (v : Fin n) :
    inAncestors G W v = true ↔ ∃ w ∈ W, v = w ∨ G.DirectedWalk v w := by
  let C := Conditioning.ofPredicate G W.contains
  have activated : C.activated v = true ↔ ∃ w ∈ W, v = w ∨ G.DirectedWalk v w := by
    change (W.contains v || C.descendantHit v) = true ↔ _
    rw [Bool.or_eq_true_iff, C.descendant_spec]
    constructor
    · rintro (here | ⟨w, member, walk⟩)
      · exact ⟨v, List.contains_iff_mem.mp here, .inl rfl⟩
      · exact ⟨w, List.contains_iff_mem.mp member, .inr walk⟩
    · rintro ⟨w, member, rfl | walk⟩
      · exact .inl (List.contains_iff_mem.mpr member)
      · exact .inr ⟨w, List.contains_iff_mem.mpr member, walk⟩
  rw [← activated, inAncestors, List.contains_iff_mem]
  constructor
  · exact activated_of_mem_conditioningAncestors G W
  · exact mem_conditioningAncestors C (fun _ h => List.contains_iff_mem.mp h)

/-- Both neighbors on the path point into the middle vertex. -/
def collider (G : DAG n) (u v w : Fin n) : Bool := G.edge u v && G.edge w v

/-- Check each interior vertex: `atCollider` at colliders, `atOther` elsewhere. -/
def interiorRule (G : DAG n) (atCollider atOther : Fin n → Bool) : List (Fin n) → Bool
  | u :: v :: w :: rest =>
    (if collider G u v w then atCollider v else atOther v) &&
      interiorRule G atCollider atOther (v :: w :: rest)
  | _ => true

/-- The path is not blocked when conditioning on `W`. -/
def unblocked (G : DAG n) (W : List (Fin n)) (p : List (Fin n)) : Bool :=
  interiorRule G (inAncestors G W) (fun v => !W.contains v) p

/-- The interior triples of a list. -/
def interiorTriples : List (Fin n) → List (Fin n × Fin n × Fin n)
  | u :: v :: w :: rest => (u, v, w) :: interiorTriples (v :: w :: rest)
  | _ => []

/-- The path passes `v` as a collider. -/
def passesAsCollider (G : DAG n) (p : List (Fin n)) (v : Fin n) : Bool :=
  (interiorTriples p).any fun t => t.2.1 == v && collider G t.1 t.2.1 t.2.2

/-- `v` is an interior noncollider of the path. -/
def passesAsNoncollider (G : DAG n) (p : List (Fin n)) (v : Fin n) : Bool :=
  (interiorTriples p).any fun t => t.2.1 == v && !collider G t.1 t.2.1 t.2.2

/-- The path has at least one collider. -/
def hasCollider (G : DAG n) (p : List (Fin n)) : Bool :=
  (interiorTriples p).any fun t => collider G t.1 t.2.1 t.2.2

/-- The two vertices are consecutive on the path, in either order. -/
def consecutive : List (Fin n) → Fin n → Fin n → Bool
  | a :: b :: rest, u, v => (a == u && b == v) || (a == v && b == u) || consecutive (b :: rest) u v
  | _, _, _ => false

/-! ## Enumerating simple paths -/

/-- Simple paths that start at `v`, contain at most `fuel` vertices after `v`,
and avoid `visited` after `v`. -/
def pathsFrom (G : DAG n) : Nat → List (Fin n) → Fin n → List (List (Fin n))
  | 0, _, v => [[v]]
  | fuel + 1, visited, v =>
    [v] :: ((List.finRange n).filter fun w => adjacent G v w && !(v :: visited).contains w).flatMap
      fun w => (pathsFrom G fuel (v :: visited) w).map (v :: ·)

theorem mem_pathsFrom (G : DAG n) (fuel : Nat) (visited : List (Fin n)) (v : Fin n)
    (p : List (Fin n)) :
    p ∈ pathsFrom G fuel visited v ↔
      ∃ rest, p = v :: rest ∧ (v :: rest).Nodup ∧ linked G (v :: rest) = true ∧
        (∀ u ∈ rest, u ∉ visited) ∧ rest.length ≤ fuel := by
  induction fuel generalizing visited v p with
  | zero =>
    simp only [pathsFrom, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨[], rfl, by simp, rfl, by simp, rfl⟩
    · rintro ⟨rest, rfl, -, -, -, rfl⟩
      rfl
  | succ fuel ih =>
    simp only [pathsFrom, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, List.mem_map, Bool.and_eq_true]
    constructor
    · rintro (rfl | ⟨w, ⟨adj, fresh⟩, q, mem, rfl⟩)
      · exact ⟨[], rfl, by simp, rfl, by simp, Nat.zero_le _⟩
      · obtain ⟨rest, rfl, nodup, link, avoid, len⟩ := (ih _ _ _).mp mem
        have fresh' : w ∉ v :: visited := by
          intro h
          have present : (v :: visited).contains w = true := List.contains_iff_mem.mpr h
          rw [present] at fresh
          exact Bool.false_ne_true fresh
        refine ⟨w :: rest, rfl, ?_, ?_, ?_, ?_⟩
        · refine List.nodup_cons.mpr ⟨?_, nodup⟩
          intro h
          rcases List.mem_cons.mp h with same | inRest
          · exact fresh' (same ▸ List.mem_cons_self)
          · exact avoid v inRest List.mem_cons_self
        · simp only [linked, adj, link, Bool.and_self]
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | inRest
          · exact fun h => fresh' (List.mem_cons_of_mem _ h)
          · exact fun h => avoid u inRest (List.mem_cons_of_mem _ h)
        · simpa using len
    · rintro ⟨rest, rfl, nodup, link, avoid, len⟩
      cases rest with
      | nil => exact Or.inl rfl
      | cons w rest =>
        right
        obtain ⟨notHead, tailNodup⟩ := List.nodup_cons.mp nodup
        have adj : adjacent G v w = true := (Bool.and_eq_true_iff.mp link).1
        have tailLink : linked G (w :: rest) = true := (Bool.and_eq_true_iff.mp link).2
        have wNotV : w ≠ v := fun h => notHead (h ▸ List.mem_cons_self)
        have wFresh : (v :: visited).contains w = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rcases List.mem_cons.mp (List.contains_iff_mem.mp h) with same | inVisited
          · exact wNotV same
          · exact avoid w List.mem_cons_self inVisited
        refine ⟨w, ⟨adj, by rw [wFresh]; rfl⟩, w :: rest, (ih _ _ _).mpr ?_, rfl⟩
        refine ⟨rest, rfl, tailNodup, tailLink, ?_, by simpa using len⟩
        intro u hu inVisited
        rcases List.mem_cons.mp inVisited with rfl | old
        · exact notHead (List.mem_cons_of_mem _ hu)
        · exact avoid u (List.mem_cons_of_mem _ hu) old

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] (l : List α) :
    ∀ m : List α, l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length := by
  induction l with
  | nil => exact fun _ _ _ => Nat.zero_le _
  | cons a l ih =>
    intro m nodup inside
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp nodup
    have present : a ∈ m := inside a List.mem_cons_self
    have smaller : l.length ≤ (m.erase a).length :=
      ih (m.erase a) rest fun b member =>
        (List.mem_erase_of_ne fun (same : b = a) => absent (same ▸ member)).mpr
          (inside b (List.mem_cons_of_mem _ member))
    rw [List.length_erase_of_mem present] at smaller
    have positive := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

private theorem length_le_of_nodup (p : List (Fin n)) (nodup : p.Nodup) : p.length ≤ n := by
  have bound := length_le_of_nodup_subset p (List.finRange n) nodup
    (fun a _ => List.mem_finRange a)
  simpa using bound

/-- All simple paths from `a` to `b`. -/
def pathsBetween (G : DAG n) (a b : Fin n) : List (List (Fin n)) :=
  (pathsFrom G n [] a).filter fun p => p.getLast? == some b

theorem mem_pathsBetween (G : DAG n) (a b : Fin n) (p : List (Fin n)) :
    p ∈ pathsBetween G a b ↔ IsPath G a b p := by
  simp only [pathsBetween, List.mem_filter, mem_pathsFrom, beq_iff_eq]
  constructor
  · rintro ⟨⟨rest, rfl, nodup, link, -, -⟩, last⟩
    exact ⟨rfl, last, nodup, link⟩
  · rintro ⟨head, last, nodup, link⟩
    cases p with
    | nil => cases head
    | cons v rest =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst head
      have bound := length_le_of_nodup _ nodup
      simp only [List.length_cons] at bound
      exact ⟨⟨rest, rfl, nodup, link, by simp, by omega⟩, last⟩

/-! ## Resilient paths (Definitions 3–5) -/

/-- Definition 3(1), with `target` for `S`: a path between `Y` and `target`
passing `X` as a collider and not blocked when conditioning on `C ∪ X`. -/
def ResilientOne (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Prop :=
  ∃ p, IsPath G y target p ∧ passesAsCollider G p x = true ∧ unblocked G (x :: C) p = true

/-- Definition 3(2): a path between `X` and `target` passing `Y` as a
collider and not blocked when conditioning on `C ∪ Y`. -/
def ResilientTwo (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Prop :=
  ∃ p, IsPath G x target p ∧ passesAsCollider G p y = true ∧ unblocked G (y :: C) p = true

/-- Definition 3(3): a path `p` between `X` and `Y` with an interior
noncollider `T` and a path `p'` between `T` and `target`, both not blocked
when conditioning on `C`. -/
def ResilientThree (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Prop :=
  ∃ p t q, IsPath G x y p ∧ passesAsNoncollider G p t = true ∧ unblocked G C p = true ∧
    IsPath G t target q ∧ unblocked G C q = true

/-- `G` contains a resilient path for `target` (Definition 3 for `target = S`,
Definition 4 for a node `Z`). -/
def HasResilientPath (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Prop :=
  ResilientOne G x y target C ∨ ResilientTwo G x y target C ∨ ResilientThree G x y target C

/-- Definition 5: no member induces a generalized resilient path. -/
def NonResilient (G : DAG n) (x y : Fin n) (C Z : List (Fin n)) : Prop :=
  ∀ z ∈ Z, ¬ HasResilientPath G x y z C

def resilientOne (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Bool :=
  (pathsBetween G y target).any fun p => passesAsCollider G p x && unblocked G (x :: C) p

def resilientTwo (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Bool :=
  (pathsBetween G x target).any fun p => passesAsCollider G p y && unblocked G (y :: C) p

def resilientThree (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Bool :=
  (pathsBetween G x y).any fun p => unblocked G C p &&
    (List.finRange n).any fun t => passesAsNoncollider G p t &&
      (pathsBetween G t target).any (unblocked G C)

def hasResilientPath (G : DAG n) (x y target : Fin n) (C : List (Fin n)) : Bool :=
  resilientOne G x y target C || resilientTwo G x y target C || resilientThree G x y target C

def nonResilient (G : DAG n) (x y : Fin n) (C Z : List (Fin n)) : Bool :=
  Z.all fun z => !hasResilientPath G x y z C

theorem resilientOne_iff (G : DAG n) (x y target : Fin n) (C : List (Fin n)) :
    resilientOne G x y target C = true ↔ ResilientOne G x y target C := by
  simp only [resilientOne, ResilientOne, List.any_eq_true, Bool.and_eq_true, mem_pathsBetween]

theorem resilientTwo_iff (G : DAG n) (x y target : Fin n) (C : List (Fin n)) :
    resilientTwo G x y target C = true ↔ ResilientTwo G x y target C := by
  simp only [resilientTwo, ResilientTwo, List.any_eq_true, Bool.and_eq_true, mem_pathsBetween]

theorem resilientThree_iff (G : DAG n) (x y target : Fin n) (C : List (Fin n)) :
    resilientThree G x y target C = true ↔ ResilientThree G x y target C := by
  simp only [resilientThree, ResilientThree, List.any_eq_true, Bool.and_eq_true, mem_pathsBetween,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, path, open_, t, middle, q, path', open'⟩
    exact ⟨p, t, q, path, middle, open_, path', open'⟩
  · rintro ⟨p, t, q, path, middle, open_, path', open'⟩
    exact ⟨p, path, open_, t, middle, q, path', open'⟩

theorem hasResilientPath_iff (G : DAG n) (x y target : Fin n) (C : List (Fin n)) :
    hasResilientPath G x y target C = true ↔ HasResilientPath G x y target C := by
  simp only [hasResilientPath, HasResilientPath, Bool.or_eq_true, resilientOne_iff,
    resilientTwo_iff, resilientThree_iff, or_assoc]

theorem nonResilient_iff (G : DAG n) (x y : Fin n) (C Z : List (Fin n)) :
    nonResilient G x y C Z = true ↔ NonResilient G x y C Z := by
  simp only [nonResilient, NonResilient, List.all_eq_true, Bool.not_eq_true',
    ← hasResilientPath_iff]
  constructor
  · intro h z hz present
    simp [h z hz] at present
  · intro h z hz
    exact Bool.eq_false_iff.mpr (h z hz)

/-! ## Drains and the drainage graph (Definition 6) -/

/-- A drain: a path between `X` and `Y` with at least one collider, whose
colliders are in `An(C ∪ S)` and whose other interior vertices are outside `C`. -/
def IsDrain (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (p : List (Fin n)) : Prop :=
  IsPath G x y p ∧ hasCollider G p = true ∧
    interiorRule G (inAncestors G (s :: C)) (fun v => !C.contains v) p = true

/-- An edge of `G` other than `X → Y` that lies on a drain, or on a directed
path from a collider of a drain to `C ∪ S`. The directed path condition is
`k ⇝ u → v ⇝ w` with `w ∈ C ∪ S`. -/
def DrainageEdge (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (u v : Fin n) : Prop :=
  G.edge u v = true ∧ ¬ (u = x ∧ v = y) ∧
    ((∃ p, IsDrain G x y s C p ∧ consecutive p u v = true) ∨
      (∃ p k, IsDrain G x y s C p ∧ passesAsCollider G p k = true ∧
        (k = u ∨ G.DirectedWalk k u) ∧ inAncestors G (s :: C) v = true))

def drainBool (G : DAG n) (s : Fin n) (C : List (Fin n)) (p : List (Fin n)) : Bool :=
  hasCollider G p && interiorRule G (inAncestors G (s :: C)) (fun v => !C.contains v) p

/-- The drains, listed by enumeration. -/
def drains (G : DAG n) (x y s : Fin n) (C : List (Fin n)) : List (List (Fin n)) :=
  (pathsBetween G x y).filter (drainBool G s C)

theorem mem_drains (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (p : List (Fin n)) :
    p ∈ drains G x y s C ↔ IsDrain G x y s C p := by
  simp only [drains, drainBool, List.mem_filter, mem_pathsBetween, IsDrain, Bool.and_eq_true]

def drainageEdgeBool (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (u v : Fin n) : Bool :=
  G.edge u v && !(u == x && v == y) &&
    ((drains G x y s C).any (fun p => consecutive p u v) ||
      (drains G x y s C).any fun p => (List.finRange n).any fun k =>
        passesAsCollider G p k && (G.conditioningAncestors [u]).contains k &&
          inAncestors G (s :: C) v)

theorem drainageEdgeBool_iff (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (u v : Fin n) :
    drainageEdgeBool G x y s C u v = true ↔ DrainageEdge G x y s C u v := by
  have toU (k : Fin n) : (G.conditioningAncestors [u]).contains k = true ↔
      k = u ∨ G.DirectedWalk k u := by
    have := inAncestors_iff G [u] k
    simp only [inAncestors, List.mem_singleton, exists_eq_left] at this
    exact this
  have notXY : ((!(u == x && v == y)) = true) ↔ ¬ (u = x ∧ v = y) := by
    by_cases hu : u = x <;> by_cases hv : v = y <;> simp [hu, hv]
  have onDrain : ((drains G x y s C).any fun p => consecutive p u v) = true ↔
      ∃ p, IsDrain G x y s C p ∧ consecutive p u v = true := by
    simp only [List.any_eq_true, mem_drains]
  have belowCollider : ((drains G x y s C).any fun p => (List.finRange n).any fun k =>
        passesAsCollider G p k && (G.conditioningAncestors [u]).contains k &&
          inAncestors G (s :: C) v) = true ↔
      ∃ p k, IsDrain G x y s C p ∧ passesAsCollider G p k = true ∧
        (k = u ∨ G.DirectedWalk k u) ∧ inAncestors G (s :: C) v = true := by
    simp only [List.any_eq_true, mem_drains, List.mem_finRange, true_and, Bool.and_eq_true, toU]
    constructor
    · rintro ⟨p, drain, k, ⟨collides, walk⟩, anc⟩
      exact ⟨p, k, drain, collides, walk, anc⟩
    · rintro ⟨p, k, drain, collides, walk, anc⟩
      exact ⟨p, drain, k, ⟨collides, walk⟩, anc⟩
  unfold drainageEdgeBool DrainageEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  rw [notXY, onDrain, belowCollider, and_assoc]

/-- The drainage graph `Ĝ` on the same vertices, with the ranks of `G`. -/
def drainage (G : DAG n) (x y s : Fin n) (C : List (Fin n)) : DAG n where
  edge := drainageEdgeBool G x y s C
  rank := G.rank
  edge_increases u v h := G.edge_increases u v (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1

/-- Two DAGs with the same arrows and ranks are equal. -/
theorem eq_of_edge_rank {G H : DAG n} (edges : ∀ u v, G.edge u v = H.edge u v)
    (ranks : ∀ v, G.rank v = H.rank v) : G = H := by
  cases G with
  | mk edgeG rankG _ =>
    cases H with
    | mk edgeH rankH _ =>
      have e : edgeG = edgeH := funext fun u => funext fun v => edges u v
      have r : rankG = rankH := funext ranks
      subst e r
      rfl

/-! ## Theorem 2's test and Equation 1 of Theorem 4 -/

/-- Theorem 2's condition on `Z`: observable, non-resilient, inside
`An(C ∪ S)`, and `(X ⊥ Y | S, C, Z)` in the drainage graph. -/
def ChenPearlTest (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (observed : Fin n → Bool)
    (Z : List (Fin n)) : Prop :=
  (∀ z ∈ Z, observed z = true) ∧ NonResilient G x y C Z ∧
    (∀ z ∈ Z, inAncestors G (s :: C) z = true) ∧
    DSeparatedBy (Conditioning.ofPredicate (drainage G x y s C) (s :: C ++ Z).contains) x y

def chenPearlTest (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (observed : Fin n → Bool)
    (Z : List (Fin n)) : Bool :=
  Z.all observed && nonResilient G x y C Z && Z.all (inAncestors G (s :: C)) &&
    (drainage G x y s C).dSeparated x y (s :: C ++ Z) == some true

theorem chenPearlTest_iff (G : DAG n) (x y s : Fin n) (C : List (Fin n)) (observed : Fin n → Bool)
    (Z : List (Fin n)) :
    chenPearlTest G x y s C observed Z = true ↔ ChenPearlTest G x y s C observed Z := by
  simp only [chenPearlTest, ChenPearlTest, Bool.and_eq_true, List.all_eq_true, nonResilient_iff,
    beq_iff_eq, dSeparated_true_iff_dSeparatedBy, and_assoc]

/-- Once the drainage graph is known, the test reads its separation part from it. -/
theorem chenPearlTest_of_drainage_eq {G H : DAG n} {x y s : Fin n} {C : List (Fin n)}
    (known : drainage G x y s C = H) (observed : Fin n → Bool) (Z : List (Fin n)) :
    chenPearlTest G x y s C observed Z =
      (Z.all observed && nonResilient G x y C Z && Z.all (inAncestors G (s :: C)) &&
        H.dSeparated x y (s :: C ++ Z) == some true) := by
  rw [chenPearlTest, known]

/-- Equation 1 for the remaining elements of `Z^S`, given the elements
already placed before them. -/
def EquationOneFrom (G : DAG n) (x y : Fin n) (C : List (Fin n)) :
    List (Fin n) → List (Fin n) → Prop
  | _, [] => True
  | earlier, t :: rest =>
    (DSeparatedBy (Conditioning.ofPredicate G (y :: C ++ earlier).contains) x t ∨
      DSeparatedBy (Conditioning.ofPredicate G (x :: C ++ earlier).contains) y t) ∧
      EquationOneFrom G x y C (earlier ++ [t]) rest

/-- Equation 1 of Theorem 4 for the ordered list `Z = (Z₁, …, Zₙ)`. -/
def EquationOne (G : DAG n) (x y s : Fin n) (C Z : List (Fin n)) : Prop :=
  EquationOneFrom G x y C [] (Z ++ [s])

def equationOneFrom (G : DAG n) (x y : Fin n) (C : List (Fin n)) :
    List (Fin n) → List (Fin n) → Bool
  | _, [] => true
  | earlier, t :: rest =>
    (G.dSeparated x t (y :: C ++ earlier) == some true ||
      G.dSeparated y t (x :: C ++ earlier) == some true) &&
      equationOneFrom G x y C (earlier ++ [t]) rest

def equationOne (G : DAG n) (x y s : Fin n) (C Z : List (Fin n)) : Bool :=
  equationOneFrom G x y C [] (Z ++ [s])

theorem equationOneFrom_iff (G : DAG n) (x y : Fin n) (C earlier rest : List (Fin n)) :
    equationOneFrom G x y C earlier rest = true ↔ EquationOneFrom G x y C earlier rest := by
  induction rest generalizing earlier with
  | nil => simp [equationOneFrom, EquationOneFrom]
  | cons t rest ih =>
    simp only [equationOneFrom, EquationOneFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      dSeparated_true_iff_dSeparatedBy, ih]

theorem equationOne_iff (G : DAG n) (x y s : Fin n) (C Z : List (Fin n)) :
    equationOne G x y s C Z = true ↔ EquationOne G x y s C Z :=
  equationOneFrom_iff G x y C [] (Z ++ [s])

end

end OpenCausalScience.Papers.ChenPearl2013.Criterion
