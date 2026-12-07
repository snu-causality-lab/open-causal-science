module
public import OpenCausalScience.Papers.VanDerZanderEtAl2015.ConditionalInstrument

/-! # Ancestral instruments from nearest separators

[Van der Zander, Textor and Liśkiewicz (2015)](https://www.ijcai.org/proceedings/2015/457),
IJCAI 2015, §4: nearest separators
([p. 3245](https://www.ijcai.org/proceedings/2015/0457.pdf#page=3)), Lemma 4.1,
Corollary 4.2 and Theorem 4.3 (algorithm ANCESTRAL-INSTRUMENT;
[p. 3246](https://www.ijcai.org/proceedings/2015/0457.pdf#page=4)), and the existence
statement of Corollary 4.5 ([p. 3247](https://www.ijcai.org/proceedings/2015/0457.pdf#page=5)).

The nearest separator is computed with `FindNearestSep(G, Y, Z, ∅, R)` of
[van der Zander and Liśkiewicz (2020)](https://proceedings.mlr.press/v115/van-der-zander20a/van-der-zander20a.pdf#page=7),
§5 and [Proposition 6.7](https://proceedings.mlr.press/v115/van-der-zander20a/van-der-zander20a.pdf#page=9),
in place of the loop over moral paths of the 2015 procedure NEAREST-SEPARATOR. The set `R`
consists of the measured non-descendants of `Y`, so the descendant test of
ANCESTRAL-INSTRUMENT is part of the allowed set. Running times are not formalized.

The main graph statement is `nearest_keeps_connection`: among separators of `Y` and `Z`
inside `R ∩ An(Y ∪ Z)`, the nearest separator keeps every d-connection to `Z`.
-/

namespace OpenCausalScience.Papers.VanDerZanderEtAl2015.NearestSeparator

open OpenCausalScience
open OpenCausalScience.Moralization
open OpenCausalScience.Papers.KimEtAl2026.BayesBall (Direction State)
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.VanDerZanderLiskiewicz2020.FindMinSepInDAG
open OpenCausalScience.Papers.VanDerZanderEtAl2015.ConditionalInstrument
open OpenCausalScience.SeparatorBoundary (reach_keep_reached_iff)

@[expose] public section

variable {n : Nat}

/-! ## Reachability in an undirected graph -/

theorem reach_mono_blocked {α : Type} {E : α → α → Prop} {X Z Z' : α → Prop} {v : α}
    (reach : Reach E X Z v) (sub : ∀ u, Z' u → Z u) : Reach E X Z' v :=
  reach.map (fun _ h => .seed h) (fun _ _ h => h) sub

theorem reach_compose {α : Type} {E : α → α → Prop} {X Z : α → Prop} {u v : α}
    (first : Reach E X Z u) (second : Reach E (· = u) Z v) : Reach E X Z v := by
  induction second with
  | seed h =>
    rw [h]
    exact first
  | step _ openVertex edge ih => exact .step ih openVertex edge

/-- If the blockers `W0 ⊆ Z0` separate `y` from `z`, no vertex reached from `y` with
blockers `Z0` can reach `z` with blockers `W0`. -/
theorem not_near_of_reach {α : Type} {E : α → α → Prop} {y z u : α} {W0 Z0 : α → Prop}
    (sub : ∀ v, W0 v → Z0 v) (separated : ¬ Reach E (· = y) W0 z)
    (near : Reach E (· = y) Z0 u) (toTarget : Reach E (· = u) W0 z) : False :=
  separated (reach_compose (reach_mono_blocked near sub) toTarget)

/-- A walk that avoids the blockers `W0` also avoids every blocker reached from `y`. -/
theorem nearest_reach {α : Type} {E : α → α → Prop} {y z start : α} {W0 Z0 near : α → Prop}
    (sub : ∀ v, W0 v → Z0 v) (separated : ¬ Reach E (· = y) W0 z)
    (reached : ∀ v, near v → Reach E (· = y) Z0 v)
    (reach : Reach E (· = start) W0 z) : Reach E (· = start) near z := by
  have main : ∀ v, Reach E (· = start) W0 v → Reach E (· = v) W0 z →
      Reach E (· = start) near v ∧ ¬ near v := by
    intro v walk
    induction walk with
    | @seed v hv =>
      intro toTarget
      exact ⟨.seed hv, fun h => not_near_of_reach sub separated (reached v h) toTarget⟩
    | @step u v _ uOpen edge ih =>
      intro toTarget
      obtain ⟨reachU, notNearU⟩ := ih (reach_compose (.step (.seed rfl) uOpen edge) toTarget)
      exact ⟨.step reachU notNearU edge,
        fun h => not_near_of_reach sub separated (reached v h) toTarget⟩
  exact (main z reach (.seed rfl)).1

/-! ## Moral graphs of ancestral sets -/

theorem moralEdge_mono {G : DAG n} {A B : Fin n → Prop} (sub : ∀ v, A v → B v) {u v : Fin n}
    (edge : moralEdge G A u v) : moralEdge G B u v := by
  obtain ⟨hu, hv, different, forward | backward | ⟨c, hc, first, last⟩⟩ := edge
  · exact ⟨sub u hu, sub v hv, different, .inl forward⟩
  · exact ⟨sub u hu, sub v hv, different, .inr (.inl backward)⟩
  · exact ⟨sub u hu, sub v hv, different, .inr (.inr ⟨c, sub c hc, first, last⟩)⟩

theorem ancestral_closed {G : DAG n} {X Y I : Fin n → Prop} {u v : Fin n}
    (anc : Ancestor G u v) (hv : ancestral G X Y I v) : ancestral G X Y I u := by
  obtain ⟨w, seed, path⟩ := hv
  exact ⟨w, seed, ancestor_trans anc path⟩

theorem ancestral_sub {G : DAG n} {X Y I B : Fin n → Prop}
    (closed : ∀ u v, Ancestor G u v → B v → B u)
    (hX : ∀ v, X v → B v) (hY : ∀ v, Y v → B v) (hI : ∀ v, I v → B v) {v : Fin n}
    (hv : ancestral G X Y I v) : B v := by
  obtain ⟨w, seed | seed | seed, path⟩ := hv
  · exact closed v w path (hX w seed)
  · exact closed v w path (hY w seed)
  · exact closed v w path (hI w seed)

theorem ancestral_super {G : DAG n} {X Y I X' Y' I' : Fin n → Prop}
    (hX : ∀ v, X v → X' v ∨ Y' v ∨ I' v) (hY : ∀ v, Y v → X' v ∨ Y' v ∨ I' v)
    (hI : ∀ v, I v → X' v ∨ Y' v ∨ I' v) {v : Fin n}
    (hv : ancestral G X Y I v) : ancestral G X' Y' I' v := by
  obtain ⟨w, seed | seed | seed, path⟩ := hv
  · exact ⟨w, hX w seed, path⟩
  · exact ⟨w, hY w seed, path⟩
  · exact ⟨w, hI w seed, path⟩

/-! ## The moral criterion for the 2020 queries -/

theorem query_left_iff {G : DAG n} {X Y W : Fin n → Prop} {v : Fin n} :
    (query G X Y W).left v = true ↔ X v := by
  classical
  simp [query]

theorem query_right_iff {G : DAG n} {X Y W : Fin n → Prop} {v : Fin n} :
    (query G X Y W).right v = true ↔ Y v := by
  classical
  simp [query]

theorem query_member_false_iff {G : DAG n} {X Y W : Fin n → Prop} {v : Fin n} :
    (query G X Y W).condition.member v = false ↔ ¬ W v := by
  classical
  simp [query, Conditioning.ofPredicate]

theorem query_relevant_iff {G : DAG n} {X Y W : Fin n → Prop} {v : Fin n} :
    (query G X Y W).relevant v ↔ ancestral G X Y W v := by
  classical
  rw [Query.relevant_iff]
  simp [query, Conditioning.ofPredicate, ancestral]

theorem query_condition {G : DAG n} {X Y W : Fin n → Prop} :
    (query G X Y W).condition = given G W := rfl

private theorem moralWalk_snoc {G : DAG n} {Q : Query G} {u v w : Fin n}
    (before : Q.MoralWalk u v) (last : Q.MoralEdge v w) : Q.MoralWalk u w := by
  induction before with
  | nil _ => exact .cons last (.nil _)
  | cons first _ ih => exact .cons first (ih last)

private theorem route_to_reach {G : DAG n} {X Y W : Fin n → Prop} {u v : Fin n}
    (walk : (query G X Y W).MoralWalk u v)
    (initialReach : Reach (moralEdge G (ancestral G X Y W)) X W u) :
    Reach (moralEdge G (ancestral G X Y W)) X W v := by
  induction walk with
  | nil _ => exact initialReach
  | @cons s t _ h _ ih =>
    have next : moralEdge G (ancestral G X Y W) s t := by
      refine ⟨query_relevant_iff.mp h.sourceRelevant, query_relevant_iff.mp h.targetRelevant,
        h.distinct, ?_⟩
      rcases h.connection with forward | backward | ⟨c, hc, first, last⟩
      · exact .inl forward
      · exact .inr (.inl backward)
      · exact .inr (.inr ⟨c, query_relevant_iff.mp hc, first, last⟩)
    exact ih (.step initialReach (query_member_false_iff.mp h.sourceOutside) next)

private theorem reach_to_route {G : DAG n} {X Y W : Fin n → Prop} {v : Fin n}
    (reach : Reach (moralEdge G (ancestral G X Y W)) X W v) (outside : ¬ W v) :
    ∃ source, X source ∧ (query G X Y W).MoralWalk source v := by
  induction reach with
  | seed hx => exact ⟨_, hx, .nil _⟩
  | step _ openVertex edge ih =>
    obtain ⟨source, hx, path⟩ := ih openVertex
    obtain ⟨hu, hv, different, adjacent⟩ := edge
    refine ⟨source, hx, moralWalk_snoc path
      ⟨query_relevant_iff.mpr hu, query_relevant_iff.mpr hv,
        query_member_false_iff.mpr openVertex, query_member_false_iff.mpr outside, different, ?_⟩⟩
    rcases adjacent with forward | backward | ⟨c, hc, first, last⟩
    · exact .inl forward
    · exact .inr (.inl backward)
    · exact .inr (.inr ⟨c, query_relevant_iff.mpr hc, first, last⟩)

/-- D-connection between two vertex sets is reachability in the moral graph of the
ancestors of the endpoints and the conditioning set. -/
theorem query_dConnection_iff_reach {G : DAG n} {X Y W : Fin n → Prop}
    (leftOutside : ∀ v, X v → ¬ W v) (rightOutside : ∀ v, Y v → ¬ W v) :
    (query G X Y W).DConnection ↔ ∃ v, Y v ∧ Reach (moralEdge G (ancestral G X Y W)) X W v := by
  rw [Query.dConnection_iff_moralConnection _
    (fun v h => query_member_false_iff.mpr (leftOutside v (query_left_iff.mp h)))
    (fun v h => query_member_false_iff.mpr (rightOutside v (query_right_iff.mp h)))]
  constructor
  · rintro ⟨u, v, hu, hv, walk⟩
    exact ⟨v, query_right_iff.mp hv, route_to_reach walk (.seed (query_left_iff.mp hu))⟩
  · rintro ⟨v, hv, reach⟩
    obtain ⟨source, hx, walk⟩ := reach_to_route reach (rightOutside v hv)
    exact ⟨source, v, query_left_iff.mpr hx, query_right_iff.mpr hv, walk⟩

theorem dConnected_iff_query {G : DAG n} {a b : Fin n} {W : Fin n → Prop} :
    DConnected (given G W) a b ↔ (query G (· = a) (· = b) W).DConnection := by
  constructor
  · intro connected
    exact ⟨a, b, query_left_iff.mpr rfl, query_right_iff.mpr rfl, connected⟩
  · rintro ⟨u, v, hu, hv, connected⟩
    rw [query_left_iff] at hu
    rw [query_right_iff] at hv
    subst hu
    subst hv
    exact connected

/-! ## Splitting an active walk at the ancestral set -/

/-- A walk that arrives at its first vertex along an arrow either follows the arrows to
its last vertex or starts at an activated vertex. -/
theorem down_start {G : DAG n} {C : Conditioning G} {u : Fin n} {visited : List (Fin n)}
    {t : State (Fin n)} (walk : ActiveWalk C (u, .down) visited t) :
    Ancestor G u t.1 ∨ C.activated u = true := by
  generalize start : (u, Direction.down) = s at walk
  induction walk generalizing u with
  | nil _ =>
    subst start
    exact .inl (.inl rfl)
  | @cons s next t rest step tail ih =>
    subst start
    rcases next with ⟨v, d⟩
    cases d with
    | up =>
      right
      exact (openTurn_collider ⟨rfl, rfl⟩).mp step.2
    | down =>
      have edge : G.edge u v = true := step.1
      rcases ih rfl with anc | act
      · exact .inl (ancestor_prepend edge anc)
      · exact .inr (activated_parent edge act)

/-- A nonempty walk that leaves its first vertex as a noncollider needs that vertex
outside the conditioning set. -/
theorem first_outside {G : DAG n} {C : Conditioning G} {v : Fin n} {visited : List (Fin n)}
    {t : State (Fin n)} (walk : ActiveWalk C (v, .up) visited t) (last : C.member t.1 = false) :
    C.member v = false := by
  cases walk with
  | nil _ => exact last
  | cons step _ => exact (openTurn_noncollider (by simp)).mp step.2

/-- An active walk that starts upward and ends in an ancestral set `A` reaches `A`
by climbing against arrows outside `A`. If the conditioning set activates only
vertices of `A`, the climb is active for every conditioning set that avoids the
complement of `A`. -/
theorem split_at_ancestral {G : DAG n} {C C' : Conditioning G} {A : Fin n → Prop}
    (closed : ∀ u v, Ancestor G u v → A v → A u)
    (activatedIn : ∀ v, C.activated v = true → A v)
    (outsideFree : ∀ v, ¬ A v → C'.member v = false)
    {s t : State (Fin n)} {visited : List (Fin n)} (walk : ActiveWalk C s visited t)
    (up : s.2 = .up) (ends : A t.1) :
    ∃ V rest front, A V ∧ ActiveWalk C (V, .up) rest t ∧ ActiveWalk C' s front (V, .up) := by
  induction walk with
  | nil s =>
    rcases s with ⟨v, d⟩
    simp only at up
    subst up
    exact ⟨v, [], [], ends, .nil _, .nil _⟩
  | @cons s next t rest step tail ih =>
    rcases s with ⟨u, d⟩
    simp only at up
    subst up
    by_cases here : A u
    · exact ⟨u, next.1 :: rest, [], here, .cons step tail, .nil _⟩
    · rcases next with ⟨v, e⟩
      cases e with
      | down =>
        exfalso
        have edge : G.edge u v = true := step.1
        apply here
        rcases down_start tail with anc | act
        · exact closed u t.1 (ancestor_prepend edge anc) ends
        · exact closed u v (.inr (.single edge)) (activatedIn v act)
      | up =>
        obtain ⟨V, rest', front, hV, restWalk, frontWalk⟩ := ih rfl ends
        exact ⟨V, rest', v :: front, hV, restWalk,
          .cons ⟨step.1, (openTurn_noncollider (by simp)).mpr (outsideFree u here)⟩ frontWalk⟩

/-! ## The nearest separator -/

/-- `FindNearestSep(G, X, Y, I, R)` (2020, §5): the allowed ancestors of `X ∪ Y ∪ I`
outside `X ∪ Y` that are reached from `X`, together with `I`; no set if `Y` is reached. -/
noncomputable def findNearestSep (G : DAG n) (X Y I R : Fin n → Prop) :
    Option (Fin n → Prop) := by
  classical
  exact if ∃ v, Y v ∧ DagReach G (ancestral G X Y I) X (initial G X Y I R) v then none
    else some (keepDagReached G (ancestral G X Y I) X I (initial G X Y I R))

theorem findNearestSep_cases (G : DAG n) (X Y I R : Fin n → Prop) :
    (findNearestSep G X Y I R = none ∧
        ∃ v, Y v ∧ DagReach G (ancestral G X Y I) X (initial G X Y I R) v) ∨
      (findNearestSep G X Y I R = some (keepDagReached G (ancestral G X Y I) X I (initial G X Y I R)) ∧
        ¬ ∃ v, Y v ∧ DagReach G (ancestral G X Y I) X (initial G X Y I R) v) := by
  classical
  by_cases connected : ∃ v, Y v ∧ DagReach G (ancestral G X Y I) X (initial G X Y I R) v
  · exact .inl ⟨by simp only [findNearestSep, ite_eq_left connected], connected⟩
  · exact .inr ⟨by simp only [findNearestSep, ite_eq_right connected], connected⟩

/-- `FindNearestSep` fails exactly when the 2020 procedure `findMinSepInDAG` fails, since
both make the same first test. -/
theorem findNearestSep_eq_none_iff (G : DAG n) (X Y I R : Fin n → Prop) :
    findNearestSep G X Y I R = none ↔ findMinSepInDAG G X Y I R = none := by
  classical
  by_cases connected : ∃ v, Y v ∧ DagReach G (ancestral G X Y I) X (initial G X Y I R) v
  · simp only [findNearestSep, findMinSepInDAG, ite_eq_left connected]
  · simp only [findNearestSep, findMinSepInDAG, ite_eq_right connected, reduceCtorEq]

/-- The ancestors of `y` or `z`. -/
def pairAncestors (G : DAG n) (y z : Fin n) : Fin n → Prop :=
  ancestral G (· = y) (· = z) (fun _ => False)

/-- The candidate blockers: allowed ancestors of `y` or `z` other than `y` and `z`. -/
def candidates (G : DAG n) (y z : Fin n) (R : Fin n → Prop) : Fin n → Prop :=
  initial G (· = y) (· = z) (fun _ => False) R

/-- The nearest separator of `y` and `z` with allowed set `R`. -/
noncomputable def nearestSep (G : DAG n) (y z : Fin n) (R : Fin n → Prop) :
    Option (Fin n → Prop) :=
  findNearestSep G (· = y) (· = z) (fun _ => False) R

/-- The 2015 notion, with condition (ii) stated for walks of the moral graph of
`An(y ∪ z)`: a vertex from which `z` can be reached avoiding some separator inside
`R ∩ An(y ∪ z)` is not in the nearest separator. -/
structure IsNearestSeparator (G : DAG n) (y z : Fin n) (R W : Fin n → Prop) : Prop where
  allowed : ∀ v, W v → R v
  ancestral : ∀ v, W v → pairAncestors G y z v
  separated : ¬ DConnected (given G W) y z
  nearest : ∀ W0 : Fin n → Prop, (∀ v, W0 v → R v ∧ pairAncestors G y z v) →
    ¬ W0 y → ¬ W0 z → ¬ DConnected (given G W0) y z →
    ∀ u, Reach (moralEdge G (pairAncestors G y z)) (· = u) W0 z → ¬ W u

section Pair

variable {G : DAG n} {y z : Fin n} {R : Fin n → Prop}

private theorem pair_seeds : ∀ v, v = y → pairAncestors G y z v :=
  fun v h => ⟨v, .inl h, .inl rfl⟩

private theorem pair_target : pairAncestors G y z z := ⟨z, .inr (.inl rfl), .inl rfl⟩

private theorem pair_closed : ∀ u v, Ancestor G u v → pairAncestors G y z v →
    pairAncestors G y z u :=
  fun _ _ anc hv => ancestral_closed anc hv

private theorem pair_reach_iff {v : Fin n} :
    DagReach G (pairAncestors G y z) (· = y) (candidates G y z R) v ↔
      Reach (moralEdge G (pairAncestors G y z)) (· = y) (candidates G y z R) v :=
  dag_reach_iff_moral_reach pair_seeds v

/-- Inside the ancestors of `y` and `z`, d-separation is separation in their moral graph. -/
theorem pair_dConnected_iff {W : Fin n → Prop} (inside : ∀ v, W v → pairAncestors G y z v)
    (yOut : ¬ W y) (zOut : ¬ W z) :
    DConnected (given G W) y z ↔ Reach (moralEdge G (pairAncestors G y z)) (· = y) W z := by
  rw [dConnected_iff_query, query_dConnection_iff_reach (fun v h => h ▸ yOut)
    (fun v h => h ▸ zOut)]
  constructor
  · rintro ⟨v, rfl, reach⟩
    refine reach.map (fun _ h => .seed h) (fun _ _ edge => moralEdge_mono ?_ edge) (fun _ h => h)
    exact fun v hv => ancestral_sub pair_closed pair_seeds (fun _ h => h ▸ pair_target) inside hv
  · intro reach
    refine ⟨z, rfl, reach.map (fun _ h => .seed h) (fun _ _ edge => moralEdge_mono ?_ edge)
      (fun _ h => h)⟩
    exact fun v hv => ancestral_super (fun _ h => .inl h) (fun _ h => .inr (.inl h))
      (fun _ h => h.elim) hv

private theorem candidates_of_separator {W0 : Fin n → Prop}
    (inside : ∀ v, W0 v → R v ∧ pairAncestors G y z v) (yOut : ¬ W0 y) (zOut : ¬ W0 z) :
    ∀ v, W0 v → candidates G y z R v := by
  intro v hv
  refine ⟨(inside v hv).1, (inside v hv).2, ?_, ?_⟩
  · rintro rfl
    exact yOut hv
  · rintro rfl
    exact zOut hv

/-- The output of `nearestSep` consists of allowed ancestors of `y` or `z` reached
from `y`, and it d-separates `y` and `z`. -/
theorem nearestSep_spec {W : Fin n → Prop} (result : nearestSep G y z R = some W) :
    (∀ v, W v → candidates G y z R v ∧
        Reach (moralEdge G (pairAncestors G y z)) (· = y) (candidates G y z R) v) ∧
      ¬ Reach (moralEdge G (pairAncestors G y z)) (· = y) (candidates G y z R) z ∧
      ¬ DConnected (given G W) y z := by
  rcases findNearestSep_cases G (· = y) (· = z) (fun _ => False) R with
    ⟨none', _⟩ | ⟨some', notReached⟩
  · rw [nearestSep, none'] at result
    cases result
  · rw [nearestSep, some'] at result
    cases result
    have members : ∀ v, keepDagReached G (pairAncestors G y z) (· = y) (fun _ => False)
        (candidates G y z R) v → candidates G y z R v ∧
          Reach (moralEdge G (pairAncestors G y z)) (· = y) (candidates G y z R) v := by
      rintro v (⟨hv, reached⟩ | impossible)
      · exact ⟨hv, pair_reach_iff.mp reached⟩
      · exact impossible.elim
    have notReach : ¬ Reach (moralEdge G (pairAncestors G y z)) (· = y)
        (candidates G y z R) z := fun reach => notReached ⟨z, rfl, pair_reach_iff.mpr reach⟩
    refine ⟨members, notReach, ?_⟩
    intro connected
    have inside : ∀ v, keepDagReached G (pairAncestors G y z) (· = y) (fun _ => False)
        (candidates G y z R) v → pairAncestors G y z v := fun v h => (members v h).1.2.1
    have reach := (pair_dConnected_iff inside (fun h => (members y h).1.2.2.1 rfl)
      (fun h => (members z h).1.2.2.2 rfl)).mp connected
    apply notReach
    apply (reach_keep_reached_iff (edge := moralEdge G (pairAncestors G y z))
      (X := (· = y)) (I := fun _ => False) (fun _ h => h.elim) z).mp
    refine reach_mono_blocked reach ?_
    rintro v (⟨hv, reached⟩ | impossible)
    · exact .inl ⟨hv, pair_reach_iff.mpr reached⟩
    · exact impossible.elim

/-- Proposition 6.7 of the 2020 paper (and Lemma 4.1 of the 2015 paper) without the
running time: the output of `nearestSep` is a nearest separator. -/
theorem nearestSep_isNearest {W : Fin n → Prop} (result : nearestSep G y z R = some W) :
    IsNearestSeparator G y z R W := by
  obtain ⟨members, _, separated⟩ := nearestSep_spec result
  refine ⟨fun v h => (members v h).1.1, fun v h => (members v h).1.2.1, separated, ?_⟩
  intro W0 inside yOut zOut separated0 u toTarget hu
  have sub := candidates_of_separator inside yOut zOut
  have notReach0 : ¬ Reach (moralEdge G (pairAncestors G y z)) (· = y) W0 z := fun reach =>
    separated0 ((pair_dConnected_iff (fun v h => (inside v h).2) yOut zOut).mpr reach)
  exact not_near_of_reach sub notReach0 (members u hu).2 toTarget

/-- If no separator exists in `R` (in the sense of the 2020 procedure), `nearestSep`
returns no set; the converse is the failure case of `find_min_sep_in_dag_correct`. -/
theorem nearestSep_eq_none_iff (allowedLeft : ¬ R y) (allowedRight : ¬ R z) :
    nearestSep G y z R = none ↔ ¬ ∃ W, IsSeparator G (· = y) (· = z) (fun _ => False) R W := by
  have correct := find_min_sep_in_dag_correct (G := G) (X := (· = y)) (Y := (· = z))
    (I := fun _ => False) (R := R) (fun _ h => h.elim) (fun v hv h => allowedLeft (h ▸ hv))
    (fun v hv h => allowedRight (h ▸ hv))
  rw [nearestSep, findNearestSep_eq_none_iff]
  constructor
  · intro none'
    rw [none'] at correct
    exact correct
  · intro noSeparator
    cases result : findMinSepInDAG G (· = y) (· = z) (fun _ => False) R with
    | none => rfl
    | some W =>
      rw [result] at correct
      exact (noSeparator ⟨W, correct.1⟩).elim

/-- The main graph statement behind Theorem 4.3. Let `W0 ⊆ R ∩ An(y ∪ z)` d-separate
`y` and `z`. Then `nearestSep` returns a set, and every vertex d-connected to `z` given
`W0` is d-connected to `z` given that set. -/
theorem nearest_keeps_connection {W0 : Fin n → Prop}
    (inside : ∀ v, W0 v → R v ∧ pairAncestors G y z v) (yOut : ¬ W0 y) (zOut : ¬ W0 z)
    (separated0 : ¬ DConnected (given G W0) y z) :
    ∃ W, nearestSep G y z R = some W ∧
      ∀ x, DConnected (given G W0) x z → DConnected (given G W) x z := by
  have sub := candidates_of_separator inside yOut zOut
  have inside0 : ∀ v, W0 v → pairAncestors G y z v := fun v h => (inside v h).2
  have notReach0 : ¬ Reach (moralEdge G (pairAncestors G y z)) (· = y) W0 z := fun reach =>
    separated0 ((pair_dConnected_iff inside0 yOut zOut).mpr reach)
  rcases findNearestSep_cases G (· = y) (· = z) (fun _ => False) R with
    ⟨_, ⟨v, rfl, reached⟩⟩ | ⟨some', _⟩
  · exact (notReach0 (reach_mono_blocked (pair_reach_iff.mp reached) sub)).elim
  obtain ⟨W, result⟩ : ∃ W, nearestSep G y z R = some W := ⟨_, some'⟩
  refine ⟨W, result, ?_⟩
  obtain ⟨members, _, separated⟩ := nearestSep_spec result
  have insideW : ∀ v, W v → pairAncestors G y z v := fun v h => (members v h).1.2.1
  have yOutW : ¬ W y := fun h => (members y h).1.2.2.1 rfl
  have zOutW : ¬ W z := fun h => (members z h).1.2.2.2 rfl
  intro x connected
  obtain ⟨_, zOutC, visited, arrival, walk, _⟩ := connected
  have activatedIn : ∀ v, (given G W0).activated v = true → pairAncestors G y z v := by
    intro v active
    obtain ⟨w, hw, anc⟩ := given_activated_iff.mp active
    exact pair_closed v w anc (inside0 w hw)
  have outsideFree : ∀ v, ¬ pairAncestors G y z v → (given G W).member v = false :=
    fun v outside => given_member_false.mpr fun h => outside (insideW v h)
  obtain ⟨V, rest, front, hV, restWalk, frontWalk⟩ :=
    split_at_ancestral pair_closed activatedIn outsideFree walk rfl pair_target
  have VOut : (given G W0).member V = false := first_outside restWalk zOutC
  -- From `V`, the target is reached in the moral graph avoiding `W0`.
  have reachV : Reach (moralEdge G (pairAncestors G y z)) (· = V) W0 z := by
    have connectedV := dConnected_iff_query.mp (dConnected_of_walk restWalk VOut zOutC)
    obtain ⟨v, same, reach⟩ := (query_dConnection_iff_reach (fun v h => h ▸ given_member_false.mp VOut)
      (fun v h => h ▸ zOut)).mp connectedV
    subst same
    refine reach.map (fun _ h => .seed h) (fun _ _ edge => moralEdge_mono ?_ edge) (fun _ h => h)
    exact fun v hv => ancestral_sub pair_closed (fun _ h => h ▸ hV) (fun _ h => h ▸ pair_target)
      inside0 hv
  have reached : ∀ v, W v → Reach (moralEdge G (pairAncestors G y z)) (· = y)
      (candidates G y z R) v := fun v h => (members v h).2
  have reachStar := nearest_reach sub notReach0 reached reachV
  have VOutW : ¬ W V := fun h => not_near_of_reach sub notReach0 (reached V h) reachV
  -- The moral walk from `V` gives a d-connection from `y` or `V` to `z` given `W`.
  have both : (query G (fun u => u = y ∨ u = V) (· = z) W).DConnection := by
    refine (query_dConnection_iff_reach ?_ (fun v h => h ▸ zOutW)).mpr ⟨z, rfl, ?_⟩
    · rintro v (rfl | rfl)
      · exact yOutW
      · exact VOutW
    refine reachStar.map (fun _ h => .seed (.inr h)) (fun _ _ edge => moralEdge_mono ?_ edge)
      (fun _ h => h)
    exact fun v hv => ancestral_super (fun _ h => .inl (.inl h)) (fun _ h => .inr (.inl h))
      (fun _ h => h.elim) hv
  obtain ⟨u, v, hu, hv, connectedUV⟩ := both
  rw [query_left_iff] at hu
  rw [query_right_iff] at hv
  subst hv
  have connectedUV' : DConnected (given G W) u v := connectedUV
  rcases hu with rfl | rfl
  · exact (separated connectedUV').elim
  · obtain ⟨_, zOutW', visited', arrival', walk', _⟩ := connectedUV'
    have whole := walk_append frontWalk walk'
    exact dConnected_of_walk whole (first_outside whole zOutW') zOutW'

end Pair

/-! ## Algorithm ANCESTRAL-INSTRUMENT -/

/-- Covariates allowed by Definition 3.2: measured non-descendants of `Y`. -/
def allowedCovariates (G : DAG n) (measured : Fin n → Prop) (y v : Fin n) : Prop :=
  measured v ∧ ¬ Ancestor G y v

/-- ANCESTRAL-INSTRUMENT with the 2020 nearest separator of `Y` and `Z` in `Gᶜ`: return it
when it does not d-separate `X` and `Z` in `Gᶜ`. -/
noncomputable def ancestralInstrument (G : DAG n) (measured : Fin n → Prop) (x y z : Fin n) :
    Option (Fin n → Prop) := by
  classical
  exact match nearestSep (G.deleteArrow x y) y z (allowedCovariates G measured y) with
    | none => none
    | some W => if DConnected (given (G.deleteArrow x y) W) x z then some W else none

theorem ancestralInstrument_eq_some {G : DAG n} {measured : Fin n → Prop} {x y z : Fin n}
    {W : Fin n → Prop} :
    ancestralInstrument G measured x y z = some W ↔
      nearestSep (G.deleteArrow x y) y z (allowedCovariates G measured y) = some W ∧
        DConnected (given (G.deleteArrow x y) W) x z := by
  classical
  unfold ancestralInstrument
  cases result : nearestSep (G.deleteArrow x y) y z (allowedCovariates G measured y) with
  | none => simp
  | some W' =>
    by_cases connected : DConnected (given (G.deleteArrow x y) W') x z
    · simp only [ite_eq_left connected, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, connected⟩
      · rintro ⟨rfl, _⟩
        rfl
    · simp only [ite_eq_right connected, reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨rfl, connected'⟩
      exact connected connected'

/-- Theorem 4.3, soundness: a returned set makes `Z` an ancestral instrument. -/
theorem ancestralInstrument_sound {G : DAG n} {measured : Fin n → Prop} {x y z : Fin n}
    {W : Fin n → Prop} (arrow : G.edge x y = true) (distinct : z ≠ x)
    (result : ancestralInstrument G measured x y z = some W) :
    IsAncestralInstrument G measured x y z W := by
  obtain ⟨nearest, connected⟩ := ancestralInstrument_eq_some.mp result
  obtain ⟨members, _, separated⟩ := nearestSep_spec nearest
  have nondescendant : ∀ v, W v → ¬ Ancestor G y v := fun v h => (members v h).1.1.2
  refine ⟨⟨arrow, distinct, fun v h => (members v h).1.1.1,
    (correlated_deleteArrow_iff nondescendant separated).mpr connected, separated,
    nondescendant⟩, ?_⟩
  intro v h
  obtain ⟨w, seed | seed | impossible, path⟩ := (members v h).1.2.1
  · exact .inl (seed ▸ path)
  · exact .inr (seed ▸ path)
  · exact impossible.elim

/-- Theorem 4.3, completeness: if `Z` is an ancestral instrument, the algorithm returns
a set. -/
theorem ancestralInstrument_complete {G : DAG n} {measured : Fin n → Prop} {x y z : Fin n}
    {W0 : Fin n → Prop} (inst : IsAncestralInstrument G measured x y z W0) :
    ∃ W, ancestralInstrument G measured x y z = some W := by
  have conditional := inst.conditional
  have inside : ∀ v, W0 v → allowedCovariates G measured y v ∧
      pairAncestors (G.deleteArrow x y) y z v := by
    intro v h
    refine ⟨⟨conditional.measured_covariates v h, conditional.nondescendant v h⟩, ?_⟩
    rcases inst.ancestral v h with anc | anc
    · exact ⟨y, .inl rfl, anc⟩
    · exact ⟨z, .inr (.inl rfl), anc⟩
  have yOut : ¬ W0 y := fun h => conditional.nondescendant y h (.inl rfl)
  have zOut : ¬ W0 z := given_member_false.mp conditional.correlated.2.1
  obtain ⟨W, nearest, keeps⟩ := nearest_keeps_connection inside yOut zOut conditional.separated
  exact ⟨W, ancestralInstrument_eq_some.mpr ⟨nearest, keeps x
    ((correlated_deleteArrow_iff conditional.nondescendant conditional.separated).mp
      conditional.correlated)⟩⟩

/-- Theorem 4.3: for an arrow `X → Y` and `Z ≠ X`, the algorithm returns a set exactly
when `Z` is an ancestral instrument. -/
theorem ancestralInstrument_isSome_iff {G : DAG n} {measured : Fin n → Prop} {x y z : Fin n}
    (arrow : G.edge x y = true) (distinct : z ≠ x) :
    (ancestralInstrument G measured x y z).isSome ↔
      ∃ W, IsAncestralInstrument G measured x y z W := by
  constructor
  · intro some'
    cases result : ancestralInstrument G measured x y z with
    | none => rw [result] at some'; cases some'
    | some W => exact ⟨W, ancestralInstrument_sound arrow distinct result⟩
  · rintro ⟨W0, inst⟩
    obtain ⟨W, result⟩ := ancestralInstrument_complete inst
    rw [result]
    rfl

/-- Corollary 4.2: if the nearest separator of `Y` and `Z` in `Gᶜ` contains `X`, then
`Z` is not an ancestral instrument. -/
theorem not_ancestral_of_treatment_mem {G : DAG n} {measured : Fin n → Prop} {x y z : Fin n}
    {W : Fin n → Prop}
    (nearest : nearestSep (G.deleteArrow x y) y z (allowedCovariates G measured y) = some W)
    (member : W x) : ¬ ∃ W0, IsAncestralInstrument G measured x y z W0 := by
  rintro ⟨W0, inst⟩
  obtain ⟨W', result⟩ := ancestralInstrument_complete inst
  obtain ⟨nearest', connected⟩ := ancestralInstrument_eq_some.mp result
  rw [nearest] at nearest'
  cases nearest'
  exact given_member_false.mp connected.1 member

/-- Theorem 3.4 with Theorem 4.3: from any conditional instrument, the old instrument or
one of its covariates is accepted by ANCESTRAL-INSTRUMENT, and the returned set makes it
an ancestral instrument. -/
theorem ancestralInstrument_of_conditional {G : DAG n} {measured : Fin n → Prop}
    {x y z : Fin n} {W : Fin n → Prop} (inst : IsConditionalInstrument G measured x y z W) :
    ∃ z' W', (z' = z ∨ W z') ∧ ancestralInstrument G measured x y z' = some W' ∧
      IsAncestralInstrument G measured x y z' W' := by
  obtain ⟨z', W'', ancestral, which, _⟩ := exists_ancestral_of_conditional inst
  obtain ⟨W', result⟩ := ancestralInstrument_complete ancestral
  exact ⟨z', W', which, result,
    ancestralInstrument_sound inst.arrow ancestral.conditional.ne_treatment result⟩

/-- Corollary 4.5 without the running time: searching the measured vertices with
ANCESTRAL-INSTRUMENT finds an instrument exactly when a measured conditional
instrument exists. -/
theorem exists_conditional_iff_search {G : DAG n} {measured : Fin n → Prop} {x y : Fin n}
    (arrow : G.edge x y = true) :
    (∃ z W, measured z ∧ IsConditionalInstrument G measured x y z W) ↔
      ∃ z, measured z ∧ z ≠ x ∧ (ancestralInstrument G measured x y z).isSome := by
  constructor
  · rintro ⟨z, W, hz, inst⟩
    obtain ⟨z', W', which, result, ancestral⟩ := ancestralInstrument_of_conditional inst
    refine ⟨z', ?_, ancestral.conditional.ne_treatment, by rw [result]; rfl⟩
    rcases which with same | inW
    · exact same ▸ hz
    · exact inst.measured_covariates z' inW
  · rintro ⟨z, hz, distinct, some'⟩
    obtain ⟨W, inst⟩ := (ancestralInstrument_isSome_iff arrow distinct).mp some'
    exact ⟨z, W, hz, inst.conditional⟩

end

end OpenCausalScience.Papers.VanDerZanderEtAl2015.NearestSeparator
