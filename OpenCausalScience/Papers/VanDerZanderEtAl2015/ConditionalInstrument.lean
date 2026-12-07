module
public import OpenCausalScience.Papers.VanDerZanderLiskiewicz2020.FindMinSepInDAG
public import OpenCausalScience.Graph.DirectedEdgeEdit

/-! # Conditional and ancestral instruments

[Van der Zander, Textor and Liśkiewicz (2015)](https://www.ijcai.org/proceedings/2015/457),
IJCAI 2015, pp. 3243–3249. Definition 3.2 (conditional instrument, after
Pearl 2009; [p. 3244](https://www.ijcai.org/proceedings/2015/0457.pdf#page=2)),
Definition 3.3 (ancestral instrument) and Theorem 3.4
([p. 3245](https://www.ijcai.org/proceedings/2015/0457.pdf#page=3)): in a DAG with an
arrow `X → Y`, a conditional instrument exists exactly when an ancestral instrument
exists.
Condition (a) is stated graphically, as in Definition 6.6 of
[van der Zander and Liśkiewicz (2020)](https://proceedings.mlr.press/v115/van-der-zander20a/van-der-zander20a.pdf#page=9):
the covariates do not d-separate the instrument from `X`.

`G.deleteArrow x y` is the paper's graph `Gᶜ`. Conditioning sets may contain only
measured vertices, so latent vertices of the DAG are allowed. The ancestral
condition uses ancestors in `Gᶜ`, which implies the reading with ancestors in `G`.

The proof of Theorem 3.4 is by induction on the size of the covariate set. If a
covariate is not an ancestor of `Y` or of the instrument, choose one with no
covariate below it. Either the instrument stays valid without it, or the first
collider on the instrument path that loses its activation leads down to that
covariate, which becomes the new instrument for the remaining covariates.
-/

namespace OpenCausalScience.Papers.VanDerZanderEtAl2015.ConditionalInstrument

open OpenCausalScience
open OpenCausalScience.Moralization
open OpenCausalScience.Papers.KimEtAl2026.BayesBall (Direction State)
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness

@[expose] public section

variable {n : Nat}

/-- The conditioning structure for a vertex set given as a predicate. -/
noncomputable def given (G : DAG n) (W : Fin n → Prop) : Conditioning G := by
  classical
  exact Conditioning.ofPredicate G fun v => decide (W v)

theorem given_member_iff {G : DAG n} {W : Fin n → Prop} {v : Fin n} :
    (given G W).member v = true ↔ W v := by
  classical
  simp [given, Conditioning.ofPredicate]

theorem given_member_false {G : DAG n} {W : Fin n → Prop} {v : Fin n} :
    (given G W).member v = false ↔ ¬ W v := by
  rw [← given_member_iff (G := G) (W := W) (v := v)]
  cases (given G W).member v <;> simp

theorem given_activated_iff {G : DAG n} {W : Fin n → Prop} {v : Fin n} :
    (given G W).activated v = true ↔ ∃ w, W w ∧ Ancestor G v w := by
  rw [Conditioning.activated, Bool.or_eq_true_iff, (given G W).descendant_spec, given_member_iff]
  constructor
  · rintro (here | ⟨w, hw, walk⟩)
    · exact ⟨v, here, .inl rfl⟩
    · exact ⟨w, given_member_iff.mp hw, .inr walk⟩
  · rintro ⟨w, hw, rfl | walk⟩
    · exact .inl hw
    · exact .inr ⟨w, given_member_iff.mpr hw, walk⟩

theorem given_activated_false {G : DAG n} {W : Fin n → Prop} {v : Fin n} :
    (given G W).activated v = false ↔ ¬ ∃ w, W w ∧ Ancestor G v w := by
  rw [← given_activated_iff (G := G) (W := W) (v := v)]
  cases (given G W).activated v <;> simp

/-! ## Directed walks and ancestors -/

theorem directed_prepend {G : DAG n} {u v w : Fin n} (edge : G.edge u v = true)
    (walk : G.DirectedWalk v w) : G.DirectedWalk u w := by
  induction walk with
  | single last => exact .extend (.single edge) last
  | extend _ last ih => exact .extend ih last

theorem directed_trans {G : DAG n} {u v w : Fin n} (first : G.DirectedWalk u v)
    (second : G.DirectedWalk v w) : G.DirectedWalk u w := by
  induction second with
  | single last => exact .extend first last
  | extend _ last ih => exact .extend ih last

theorem ancestor_trans {G : DAG n} {u v w : Fin n} (first : Ancestor G u v)
    (second : Ancestor G v w) : Ancestor G u w := by
  rcases first with rfl | first
  · exact second
  rcases second with rfl | second
  · exact .inr first
  · exact .inr (directed_trans first second)

theorem ancestor_prepend {G : DAG n} {u v w : Fin n} (edge : G.edge u v = true)
    (rest : Ancestor G v w) : Ancestor G u w :=
  ancestor_trans (.inr (.single edge)) rest

theorem ancestor_snoc {G : DAG n} {u v w : Fin n} (first : Ancestor G u v)
    (edge : G.edge v w = true) : Ancestor G u w :=
  ancestor_trans first (.inr (.single edge))

theorem directed_of_ancestor_ne {G : DAG n} {u v : Fin n} (anc : Ancestor G u v) (ne : u ≠ v) :
    G.DirectedWalk u v :=
  anc.resolve_left ne

theorem activated_parent {G : DAG n} {C : Conditioning G} {u v : Fin n}
    (edge : G.edge u v = true) (active : C.activated v = true) : C.activated u = true := by
  apply Bool.or_eq_true_iff.mpr
  right
  apply (C.descendant_spec u).mpr
  rcases Bool.or_eq_true_iff.mp active with member | descendant
  · exact ⟨v, member, .single edge⟩
  · obtain ⟨w, member, downward⟩ := (C.descendant_spec v).mp descendant
    exact ⟨w, member, directed_prepend edge downward⟩

theorem member_false_of_inactive {G : DAG n} {C : Conditioning G} {u : Fin n}
    (inactive : C.activated u = false) : C.member u = false :=
  (Bool.or_eq_false_iff.mp inactive).1

theorem inactive_child {G : DAG n} {C : Conditioning G} {u v : Fin n}
    (inactive : C.activated u = false) (edge : G.edge u v = true) : C.activated v = false := by
  cases h : C.activated v with
  | false => rfl
  | true => simp [activated_parent edge h] at inactive

/-! ## Active walks -/

theorem openTurn_collider {G : DAG n} {C : Conditioning G} {s : State (Fin n)} {d : Direction}
    (collider : s.2 = .down ∧ d = .up) : OpenTurn C s d ↔ C.activated s.1 = true := by
  unfold OpenTurn
  split
  · exact Iff.rfl
  · rename_i h
    exact absurd collider h

theorem openTurn_noncollider {G : DAG n} {C : Conditioning G} {s : State (Fin n)} {d : Direction}
    (noncollider : ¬ (s.2 = .down ∧ d = .up)) : OpenTurn C s d ↔ C.member s.1 = false := by
  unfold OpenTurn
  split
  · rename_i h
    exact absurd h noncollider
  · exact Iff.rfl

theorem walk_append {G : DAG n} {C : Conditioning G} {s t u : State (Fin n)}
    {first second : List (Fin n)} (before : ActiveWalk C s first t)
    (after : ActiveWalk C t second u) : ActiveWalk C s (first ++ second) u := by
  induction before with
  | nil _ => exact after
  | cons step _ ih => exact .cons step (ih after)

theorem dConnected_of_walk {G : DAG n} {C : Conditioning G} {a b : Fin n} {d : Direction}
    {visited : List (Fin n)} (walk : ActiveWalk C (a, .up) visited (b, d))
    (startOut : C.member a = false) (endOut : C.member b = false) : DConnected C a b := by
  obtain ⟨shorter, ⟨v, arrival⟩, simple, endpoint, nodup, _⟩ := walk.to_simple
  change v = b at endpoint
  subst endpoint
  exact ⟨startOut, endOut, shorter, arrival, simple, nodup⟩

theorem walk_last_mem {G : DAG n} {C : Conditioning G} {s t : State (Fin n)}
    {visited : List (Fin n)} (walk : ActiveWalk C s visited t) (nonempty : visited ≠ []) :
    t.1 ∈ visited := by
  induction walk with
  | nil _ => exact (nonempty rfl).elim
  | @cons _ next _ rest _ tail ih =>
    cases rest with
    | nil =>
      cases tail
      simp
    | cons a rest => exact List.mem_cons_of_mem _ (ih (by simp))

/-- Change the arrival at the first vertex to `up`; the first turn is then a
noncollider, which needs that vertex to lie outside the conditioning set. -/
theorem rebase_up {G : DAG n} {C : Conditioning G} {c : Fin n} {d : Direction}
    {visited : List (Fin n)} {t : State (Fin n)} (walk : ActiveWalk C (c, d) visited t)
    (outside : C.member c = false) :
    ∃ t', t'.1 = t.1 ∧ ActiveWalk C (c, .up) visited t' := by
  cases walk with
  | nil _ => exact ⟨(c, .up), rfl, .nil _⟩
  | cons step tail =>
    refine ⟨t, rfl, .cons ⟨step.1, ?_⟩ tail⟩
    simp [OpenTurn, outside]

/-- Either the walk is empty or it ends with a step. -/
theorem walk_unsnoc {G : DAG n} {C : Conditioning G} {s t : State (Fin n)}
    {visited : List (Fin n)} (walk : ActiveWalk C s visited t) :
    (visited = [] ∧ s = t) ∨ ∃ before front, ActiveWalk C s front before ∧
      ActiveStep C before t ∧ front.length < visited.length := by
  induction walk with
  | nil _ => exact .inl ⟨rfl, rfl⟩
  | @cons s next t rest step tail ih =>
    rcases ih with ⟨empty, same⟩ | ⟨before, front, first, last, shorter⟩
    · subst empty
      subst same
      exact .inr ⟨s, [], .nil _, step, by simp⟩
    · exact .inr ⟨before, next.1 :: front, .cons step first, last, by simp only [List.length_cons]; omega⟩

/-- If a walk arrives upward at its last vertex, that vertex is an ancestor of the
start or of the conditioning set. -/
theorem upward_end {G : DAG n} {C : Conditioning G} {s t : State (Fin n)}
    {visited : List (Fin n)} (walk : ActiveWalk C s visited t) (up : t.2 = .up) :
    Ancestor G t.1 s.1 ∨ C.activated t.1 = true := by
  induction len : visited.length using Nat.strongRecOn generalizing t visited with
  | ind bound ih =>
    rcases walk_unsnoc walk with ⟨_, rfl⟩ | ⟨before, front, first, step, shorter⟩
    · exact .inl (.inl rfl)
    · have edge : G.edge t.1 before.1 = true := by
        have move := step.1
        rcases t with ⟨v, d⟩
        cases d
        · simpa [Move] using move
        · simp at up
      by_cases collider : before.2 = .down
      · have active : C.activated before.1 = true := by
          have turn := step.2
          rw [openTurn_collider ⟨collider, up⟩] at turn
          exact turn
        exact .inr (activated_parent edge active)
      · have beforeUp : before.2 = .up := by
          cases h : before.2 with
          | up => rfl
          | down => exact (collider h).elim
        rcases ih front.length (len ▸ shorter) first beforeUp rfl with anc | active
        · exact .inl (ancestor_prepend edge anc)
        · exact .inr (activated_parent edge active)

/-- Below a vertex that the conditioning set does not activate, a directed walk is
an active walk of noncolliders. -/
theorem descend {G : DAG n} {C : Conditioning G} {c v : Fin n}
    (inactive : C.activated c = false) (path : G.DirectedWalk c v) (d : Direction) :
    C.activated v = false ∧ ∃ visited, ActiveWalk C (c, d) visited (v, .down) := by
  induction path with
  | @single w edge =>
    refine ⟨inactive_child inactive edge, [w], .cons (next := (w, .down)) ⟨edge, ?_⟩ (.nil _)⟩
    simp [OpenTurn, member_false_of_inactive inactive]
  | @extend u w _ edge ih =>
    obtain ⟨before, visited, walk⟩ := ih
    refine ⟨inactive_child before edge, visited ++ [w], walk_append walk
      (.cons (next := (w, .down)) ⟨edge, ?_⟩ (.nil _))⟩
    simp [OpenTurn, member_false_of_inactive before]

/-- Climb a directed walk against its arrows through vertices outside `W`. -/
theorem climb {G : DAG n} {W : Fin n → Prop} {c u : Fin n} (path : G.DirectedWalk c u)
    (outside : ∀ t, G.DirectedWalk c t → Ancestor G t u → ¬ W t) :
    ∃ visited, ActiveWalk (given G W) (u, .up) visited (c, .up) := by
  induction path with
  | @single w edge =>
    refine ⟨[c], .cons (next := (c, .up)) ⟨edge, ?_⟩ (.nil _)⟩
    simp [OpenTurn, given_member_false.mpr (outside w (.single edge) (.inl rfl))]
  | @extend t w first edge ih =>
    obtain ⟨visited, walk⟩ := ih fun t' walk' anc => outside t' walk' (ancestor_snoc anc edge)
    refine ⟨t :: visited, .cons (next := (t, .up)) ⟨edge, ?_⟩ walk⟩
    simp [OpenTurn, given_member_false.mpr (outside w (.extend first edge) (.inl rfl))]

/-- From a conditioned vertex reached by an arrow, climb to an ancestor `c` whose
only conditioned descendant is that vertex. -/
theorem ascend {G : DAG n} {W : Fin n → Prop} {c w0 : Fin n} (hw0 : W w0)
    (path : G.DirectedWalk c w0) (only : ∀ t, Ancestor G c t → W t → t = w0) :
    ∃ visited, ActiveWalk (given G W) (w0, .down) visited (c, .up) := by
  have collider : (given G W).activated w0 = true := given_activated_iff.mpr ⟨w0, hw0, .inl rfl⟩
  cases path with
  | single edge =>
    refine ⟨[c], .cons (next := (c, .up)) ⟨edge, ?_⟩ (.nil _)⟩
    simp [OpenTurn, collider]
  | @extend t _ first edge =>
    have noCycle : ∀ t', G.DirectedWalk c t' → Ancestor G t' t → ¬ W t' := by
      intro t' walk' anc member
      have same := only t' (.inr walk') member
      subst same
      rcases anc with same | below
      · subst same
        exact G.no_directed_cycle _ (.single edge)
      · exact G.no_directed_cycle _ (.extend below edge)
    obtain ⟨visited, walk⟩ := climb first noCycle
    refine ⟨t :: visited, .cons (next := (t, .up)) ⟨edge, ?_⟩ walk⟩
    simp [OpenTurn, collider]

/-- Either every collider of a walk stays active for a smaller conditioning set, or
there is a first collider that loses its activation. -/
theorem split_first_inactive {G : DAG n} {W W' : Fin n → Prop} (sub : ∀ v, W' v → W v)
    {s t : State (Fin n)} {visited : List (Fin n)} (walk : ActiveWalk (given G W) s visited t) :
    ActiveWalk (given G W') s visited t ∨
      ∃ c front back, ActiveWalk (given G W') s front (c, .down) ∧
        (given G W).activated c = true ∧ (given G W').activated c = false ∧
        ActiveWalk (given G W) (c, .down) back t := by
  induction walk with
  | nil _ => exact .inl (.nil _)
  | @cons s next t rest step tail ih =>
    by_cases turn : OpenTurn (given G W') s next.2
    · rcases ih with whole | ⟨c, front, back, first, active, inactive, last⟩
      · exact .inl (.cons ⟨step.1, turn⟩ whole)
      · exact .inr ⟨c, next.1 :: front, back, .cons ⟨step.1, turn⟩ first, active, inactive, last⟩
    · have collider : s.2 = .down ∧ next.2 = .up := by
        by_cases h : s.2 = .down ∧ next.2 = .up
        · exact h
        · exfalso
          apply turn
          have before := step.2
          rw [openTurn_noncollider h] at before ⊢
          exact given_member_false.mpr fun hw => given_member_false.mp before (sub _ hw)
      have active : (given G W).activated s.1 = true := by
        have before := step.2
        rw [openTurn_collider collider] at before
        exact before
      have inactive : (given G W').activated s.1 = false := by
        rw [openTurn_collider collider] at turn
        cases h : (given G W').activated s.1 with
        | false => rfl
        | true => exact (turn h).elim
      rcases s with ⟨c, d⟩
      have down : d = .down := collider.1
      subst down
      exact .inr ⟨c, [], _, .nil _, active, inactive, .cons step tail⟩

/-! ## Removing the arrow `X → Y` -/

theorem ancestor_of_deleteArrow {G : DAG n} {x y u v : Fin n}
    (anc : Ancestor (G.deleteArrow x y) u v) : Ancestor G u v := by
  rcases anc with rfl | walk
  · exact .inl rfl
  · apply Or.inr
    induction walk with
    | single edge => exact .single ((DAG.deleteArrow_edge_iff G x y _ _).mp edge).1
    | extend _ edge ih => exact .extend ih ((DAG.deleteArrow_edge_iff G x y _ _).mp edge).1

/-- Ancestors of a vertex that is not below `Y` are unchanged by deleting `X → Y`. -/
theorem ancestor_deleteArrow_of_not_below {G : DAG n} {x y u v : Fin n}
    (anc : Ancestor G u v) (notBelow : ¬ Ancestor G y v) : Ancestor (G.deleteArrow x y) u v := by
  rcases anc with rfl | walk
  · exact .inl rfl
  · apply Or.inr
    induction walk with
    | @single w edge =>
      apply DAG.DirectedWalk.single
      refine (DAG.deleteArrow_edge_iff G x y _ _).mpr ⟨edge, ?_⟩
      rintro ⟨_, rfl⟩
      exact notBelow (.inl rfl)
    | @extend t w _ edge ih =>
      refine .extend (ih fun below => notBelow (ancestor_snoc below edge)) ?_
      refine (DAG.deleteArrow_edge_iff G x y _ _).mpr ⟨edge, ?_⟩
      rintro ⟨_, rfl⟩
      exact notBelow (.inl rfl)

/-- Every active walk of `Gᶜ` is active in `G`. -/
theorem walk_of_deleteArrow {G : DAG n} {x y : Fin n} {W : Fin n → Prop}
    {s t : State (Fin n)} {visited : List (Fin n)}
    (walk : ActiveWalk (given (G.deleteArrow x y) W) s visited t) :
    ActiveWalk (given G W) s visited t := by
  induction walk with
  | nil _ => exact .nil _
  | @cons s next _ _ step _ ih =>
    refine .cons ⟨?_, ?_⟩ ih
    · have move := step.1
      rcases next with ⟨v, d⟩
      cases d
      · exact ((DAG.deleteArrow_edge_iff G x y _ _).mp move).1
      · exact ((DAG.deleteArrow_edge_iff G x y _ _).mp move).1
    · have turn := step.2
      by_cases collider : s.2 = .down ∧ next.2 = .up
      · rw [openTurn_collider collider] at turn ⊢
        obtain ⟨w, hw, anc⟩ := given_activated_iff.mp turn
        exact given_activated_iff.mpr ⟨w, hw, ancestor_of_deleteArrow anc⟩
      · rw [openTurn_noncollider collider] at turn ⊢
        exact given_member_false.mpr (given_member_false.mp turn)

/-- An active walk of `G` either avoids the arrow `X → Y`, or has a suffix in `Gᶜ`
that starts at `X` arriving upward or at `Y` arriving downward. -/
theorem walk_split_arrow {G : DAG n} {x y : Fin n} {W : Fin n → Prop}
    (nondescendant : ∀ v, W v → ¬ Ancestor G y v)
    {s t : State (Fin n)} {visited : List (Fin n)} (walk : ActiveWalk (given G W) s visited t) :
    ActiveWalk (given (G.deleteArrow x y) W) s visited t ∨
      (∃ rest, ActiveWalk (given (G.deleteArrow x y) W) (x, .up) rest t) ∨
      (∃ rest, ActiveWalk (given (G.deleteArrow x y) W) (y, .down) rest t) := by
  induction walk with
  | nil _ => exact .inl (.nil _)
  | @cons s next t rest step tail ih =>
    rcases ih with whole | fromX | fromY
    · have turn : OpenTurn (given (G.deleteArrow x y) W) s next.2 := by
        have before := step.2
        by_cases collider : s.2 = .down ∧ next.2 = .up
        · rw [openTurn_collider collider] at before ⊢
          obtain ⟨w, hw, anc⟩ := given_activated_iff.mp before
          exact given_activated_iff.mpr
            ⟨w, hw, ancestor_deleteArrow_of_not_below anc (nondescendant w hw)⟩
        · rw [openTurn_noncollider collider] at before ⊢
          exact given_member_false.mpr (given_member_false.mp before)
      rcases next with ⟨v, d⟩
      cases d with
      | up =>
        have edge : G.edge v s.1 = true := step.1
        by_cases arrow : v = x ∧ s.1 = y
        · obtain ⟨rfl, _⟩ := arrow
          exact .inr (.inl ⟨rest, whole⟩)
        · exact .inl (.cons ⟨(DAG.deleteArrow_edge_iff G x y _ _).mpr ⟨edge, arrow⟩, turn⟩ whole)
      | down =>
        have edge : G.edge s.1 v = true := step.1
        by_cases arrow : s.1 = x ∧ v = y
        · obtain ⟨_, rfl⟩ := arrow
          exact .inr (.inr ⟨rest, whole⟩)
        · exact .inl (.cons ⟨(DAG.deleteArrow_edge_iff G x y _ _).mpr ⟨edge, arrow⟩, turn⟩ whole)
    · exact .inr (.inl fromX)
    · exact .inr (.inr fromY)

/-- Under conditions (b) and (c), condition (a) has the same meaning in `G` and in `Gᶜ`. -/
theorem correlated_deleteArrow_iff {G : DAG n} {x y z : Fin n} {W : Fin n → Prop}
    (nondescendant : ∀ v, W v → ¬ Ancestor G y v)
    (separated : ¬ DConnected (given (G.deleteArrow x y) W) y z) :
    DConnected (given G W) x z ↔ DConnected (given (G.deleteArrow x y) W) x z := by
  constructor
  · rintro ⟨xOut, zOut, visited, arrival, walk, _⟩
    have xOut' : (given (G.deleteArrow x y) W).member x = false :=
      given_member_false.mpr (given_member_false.mp xOut)
    have zOut' : (given (G.deleteArrow x y) W).member z = false :=
      given_member_false.mpr (given_member_false.mp zOut)
    rcases walk_split_arrow nondescendant walk with whole | ⟨rest, fromX⟩ | ⟨rest, fromY⟩
    · exact dConnected_of_walk whole xOut' zOut'
    · exact dConnected_of_walk fromX xOut' zOut'
    · have yOut : (given (G.deleteArrow x y) W).member y = false :=
        given_member_false.mpr fun hy => nondescendant y hy (.inl rfl)
      obtain ⟨⟨v, d⟩, same, walk'⟩ := rebase_up fromY yOut
      change v = z at same
      subst same
      exact (separated (dConnected_of_walk walk' yOut zOut')).elim
  · rintro ⟨xOut, zOut, visited, arrival, walk, nodup⟩
    exact ⟨given_member_false.mpr (given_member_false.mp xOut),
      given_member_false.mpr (given_member_false.mp zOut), visited, arrival,
      walk_of_deleteArrow walk, nodup⟩

/-! ## Separation after dropping a covariate -/

/-- Remove one vertex from a set. -/
def drop (W : Fin n → Prop) (w0 : Fin n) : Fin n → Prop := fun u => W u ∧ u ≠ w0

/-- The singleton d-connection query between `a` and `b`. -/
noncomputable def pairQuery (G : DAG n) (a b : Fin n) (W : Fin n → Prop) : Query G := by
  classical
  exact ⟨fun v => decide (v = a), fun v => decide (v = b), given G W⟩

theorem pairQuery_left_iff {G : DAG n} {a b : Fin n} {W : Fin n → Prop} {v : Fin n} :
    (pairQuery G a b W).left v = true ↔ v = a := by
  classical
  simp [pairQuery]

theorem pairQuery_right_iff {G : DAG n} {a b : Fin n} {W : Fin n → Prop} {v : Fin n} :
    (pairQuery G a b W).right v = true ↔ v = b := by
  classical
  simp [pairQuery]

theorem pairQuery_dConnection_iff {G : DAG n} {a b : Fin n} {W : Fin n → Prop} :
    (pairQuery G a b W).DConnection ↔ DConnected (given G W) a b := by
  constructor
  · rintro ⟨u, v, hu, hv, connected⟩
    rw [pairQuery_left_iff] at hu
    rw [pairQuery_right_iff] at hv
    subst hu
    subst hv
    exact connected
  · intro connected
    exact ⟨a, b, pairQuery_left_iff.mpr rfl, pairQuery_right_iff.mpr rfl, connected⟩

theorem pairQuery_relevant_iff {G : DAG n} {a b : Fin n} {W : Fin n → Prop} {v : Fin n} :
    (pairQuery G a b W).relevant v ↔ ∃ w, (w = a ∨ w = b ∨ W w) ∧ Ancestor G v w := by
  rw [Query.relevant_iff]
  constructor
  · rintro ⟨w, h, anc⟩
    refine ⟨w, ?_, anc⟩
    rcases h with h | h | h
    · exact .inl (pairQuery_left_iff.mp h)
    · exact .inr (.inl (pairQuery_right_iff.mp h))
    · exact .inr (.inr (given_member_iff.mp h))
  · rintro ⟨w, h, anc⟩
    refine ⟨w, ?_, anc⟩
    rcases h with h | h | h
    · exact .inl (pairQuery_left_iff.mpr h)
    · exact .inr (.inl (pairQuery_right_iff.mpr h))
    · exact .inr (.inr (given_member_iff.mpr h))

theorem pairQuery_outside {G : DAG n} {a b : Fin n} {W : Fin n → Prop} (aOut : ¬ W a)
    (bOut : ¬ W b) :
    (∀ v, (pairQuery G a b W).left v = true → (pairQuery G a b W).condition.member v = false) ∧
      ∀ v, (pairQuery G a b W).right v = true → (pairQuery G a b W).condition.member v = false := by
  constructor
  · intro v hv
    rw [pairQuery_left_iff.mp hv]
    exact given_member_false.mpr aOut
  · intro v hv
    rw [pairQuery_right_iff.mp hv]
    exact given_member_false.mpr bOut

/-- A covariate that is not an ancestor of the endpoints or of the remaining
covariates can be dropped without destroying d-separation. -/
theorem separated_drop {G : DAG n} {a b w0 : Fin n} {W : Fin n → Prop}
    (separated : ¬ DConnected (given G W) a b) (aOut : ¬ W a) (bOut : ¬ W b)
    (far : ∀ t, (t = a ∨ t = b ∨ (W t ∧ t ≠ w0)) → ¬ Ancestor G w0 t) :
    ¬ DConnected (given G (drop W w0)) a b := by
  have relevant {v : Fin n} (h : (pairQuery G a b (drop W w0)).relevant v) :
      (pairQuery G a b W).relevant v := by
    obtain ⟨w, hw, anc⟩ := pairQuery_relevant_iff.mp h
    exact pairQuery_relevant_iff.mpr ⟨w, hw.imp_right (Or.imp_right And.left), anc⟩
  have outside {v : Fin n} (h : (pairQuery G a b (drop W w0)).relevant v)
      (out : (pairQuery G a b (drop W w0)).condition.member v = false) :
      (pairQuery G a b W).condition.member v = false := by
    apply given_member_false.mpr
    intro hv
    by_cases same : v = w0
    · subst same
      obtain ⟨w, hw, anc⟩ := pairQuery_relevant_iff.mp h
      exact far w hw anc
    · exact given_member_false.mp out ⟨hv, same⟩
  have transfer {u v : Fin n} (walk : (pairQuery G a b (drop W w0)).MoralWalk u v) :
      (pairQuery G a b W).MoralWalk u v := by
    induction walk with
    | nil _ => exact .nil _
    | cons edge _ ih =>
      refine .cons ⟨relevant edge.sourceRelevant, relevant edge.targetRelevant,
        outside edge.sourceRelevant edge.sourceOutside,
        outside edge.targetRelevant edge.targetOutside, edge.distinct, ?_⟩ ih
      rcases edge.connection with forward | backward | ⟨c, hc, first, last⟩
      · exact .inl forward
      · exact .inr (.inl backward)
      · exact .inr (.inr ⟨c, relevant hc, first, last⟩)
  intro connected
  apply separated
  have out := pairQuery_outside (G := G) aOut bOut
  have out' := pairQuery_outside (G := G) (W := drop W w0) (fun h => aOut h.1) (fun h => bOut h.1)
  obtain ⟨u, v, hu, hv, walk⟩ :=
    (Query.dConnection_iff_moralConnection _ out'.1 out'.2).mp
      (pairQuery_dConnection_iff.mpr connected)
  exact pairQuery_dConnection_iff.mp
    ((Query.dConnection_iff_moralConnection _ out.1 out.2).mpr ⟨u, v, hu, hv, transfer walk⟩)

/-! ## Instruments -/

/-- Definition 3.2 with condition (a) in the graphical form of Definition 6.6 of
the 2020 paper. `G.deleteArrow x y` is `Gᶜ`. D-connection is symmetric; the
statements fix the orientation from `X` and from `Y` to the instrument. -/
structure IsConditionalInstrument (G : DAG n) (measured : Fin n → Prop)
    (x y z : Fin n) (W : Fin n → Prop) : Prop where
  arrow : G.edge x y = true
  ne_treatment : z ≠ x
  measured_covariates : ∀ v, W v → measured v
  correlated : DConnected (given G W) x z
  separated : ¬ DConnected (given (G.deleteArrow x y) W) y z
  nondescendant : ∀ v, W v → ¬ Ancestor G y v

/-- Definition 3.3. The covariates are ancestors of `Y` or of the instrument in `Gᶜ`. -/
structure IsAncestralInstrument (G : DAG n) (measured : Fin n → Prop)
    (x y z : Fin n) (W : Fin n → Prop) : Prop where
  conditional : IsConditionalInstrument G measured x y z W
  ancestral : ∀ v, W v → Ancestor (G.deleteArrow x y) v y ∨ Ancestor (G.deleteArrow x y) v z

/-- Conditions (a) and (b) inside one DAG, with the allowed covariates fixed. -/
structure InstrumentIn (G : DAG n) (allowed : Fin n → Prop) (x y z : Fin n)
    (W : Fin n → Prop) : Prop where
  allowed_covariates : ∀ v, W v → allowed v
  correlated : DConnected (given G W) x z
  separated : ¬ DConnected (given G W) y z

/-- Number of vertices in a set. -/
noncomputable def size (W : Fin n → Prop) : Nat := by
  classical
  exact (List.finRange n).countP fun v => decide (W v)

private theorem countP_lt {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) →
      ∀ a ∈ l, q a = true → p a = false → l.countP p < l.countP q := by
  intro l
  induction l with
  | nil => intro _ a mem; cases mem
  | cons b l ih =>
    intro sub a mem hq hp
    have subTail : ∀ c ∈ l, p c = true → q c = true :=
      fun c hc => sub c (List.mem_cons_of_mem _ hc)
    have mono : l.countP p ≤ l.countP q := List.countP_mono_left subTail
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp mem with same | later
    · subst same
      simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
      omega
    · have strict := ih subTail a later hq hp
      have step : (if p b = true then 1 else 0) ≤ (if q b = true then 1 else 0) := by
        cases hpb : p b
        · simp
        · simp [sub b (by simp) hpb]
      omega

theorem size_drop_lt {W : Fin n → Prop} {w0 : Fin n} (hw0 : W w0) :
    size (drop W w0) < size W := by
  classical
  unfold size
  refine countP_lt _ _ _ ?_ w0 (List.mem_finRange w0) ?_ ?_
  · intro a _ h
    exact decide_eq_true (of_decide_eq_true h).1
  · exact decide_eq_true hw0
  · exact decide_eq_false fun h => h.2 rfl

/-- A vertex with a property has a descendant with the property and no proper
descendant with it. -/
theorem exists_lowest {G : DAG n} (P : Fin n → Prop) {v : Fin n} (hv : P v) :
    ∃ w, P w ∧ ∀ u, P u → ¬ G.DirectedWalk w u := by
  classical
  induction height : G.rankBound - G.rank v using Nat.strongRecOn generalizing v with
  | ind heightValue ih =>
    by_cases lowest : ∀ u, P u → ¬ G.DirectedWalk v u
    · exact ⟨v, hv, lowest⟩
    · obtain ⟨u, hu, walk⟩ : ∃ u, P u ∧ G.DirectedWalk v u := by
        apply Classical.byContradiction
        intro none
        exact lowest fun u hu walk => none ⟨u, hu, walk⟩
      have higher := G.rank_lt_of_directedWalk walk
      have bound := G.rank_lt_bound u
      exact ih (G.rankBound - G.rank u) (by omega) hu rfl

/-- Reuse a simple walk that ends at `w0` for a set enlarged by `w0`. -/
theorem lift_walk_to_dropped {G : DAG n} {W : Fin n → Prop} {w0 : Fin n}
    {s t : State (Fin n)} {visited : List (Fin n)}
    (walk : ActiveWalk (given G (drop W w0)) s visited t) (nodup : (s.1 :: visited).Nodup)
    (ends : t.1 = w0) : ActiveWalk (given G W) s visited t := by
  induction walk with
  | nil _ => exact .nil _
  | @cons s next t rest step tail ih =>
    have notLast : s.1 ≠ w0 := by
      intro same
      have mem : t.1 ∈ next.1 :: rest := walk_last_mem (.cons step tail) (by simp)
      apply (List.nodup_cons.mp nodup).1
      rw [same, ← ends]
      exact mem
    refine .cons ⟨step.1, ?_⟩ (ih (List.nodup_cons.mp nodup).2 ends)
    have turn := step.2
    by_cases collider : s.2 = .down ∧ next.2 = .up
    · rw [openTurn_collider collider] at turn ⊢
      obtain ⟨u, hu, anc⟩ := given_activated_iff.mp turn
      exact given_activated_iff.mpr ⟨u, hu.1, anc⟩
    · rw [openTurn_noncollider collider] at turn ⊢
      exact given_member_false.mpr fun h => given_member_false.mp turn ⟨h, notLast⟩

/-- One step of the induction behind Theorem 3.4, inside `Gᶜ`: replace the
instrument or drop a covariate that is not an ancestor of `Y` or of the instrument. -/
theorem drop_far_covariate {Gc : DAG n} {allowed : Fin n → Prop} {x y z : Fin n}
    {W : Fin n → Prop} (yNotAllowed : ¬ allowed y) (inst : InstrumentIn Gc allowed x y z W)
    (notAncestral : ¬ ∀ v, W v → Ancestor Gc v y ∨ Ancestor Gc v z) :
    ∃ z' w0, W w0 ∧ (z' = z ∨ z' = w0) ∧ InstrumentIn Gc allowed x y z' (drop W w0) := by
  classical
  obtain ⟨v, hv⟩ := Classical.not_forall.mp notAncestral
  have hvW : W v := Classical.byContradiction fun h => hv fun hw => (h hw).elim
  have hvFar : ¬ (Ancestor Gc v y ∨ Ancestor Gc v z) := fun h => hv fun _ => h
  obtain ⟨w0, ⟨hw0, w0Far⟩, lowest⟩ :=
    exists_lowest (G := Gc) (fun u => W u ∧ ¬ (Ancestor Gc u y ∨ Ancestor Gc u z)) ⟨hvW, hvFar⟩
  have noneBelow : ∀ u, W u → ¬ Gc.DirectedWalk w0 u := by
    intro u hu walk
    refine lowest u ⟨hu, ?_⟩ walk
    rintro (above | above)
    · exact w0Far (.inl (ancestor_trans (.inr walk) above))
    · exact w0Far (.inr (ancestor_trans (.inr walk) above))
  have sub : ∀ u, drop W w0 u → W u := fun _ h => h.1
  have yOut : ¬ W y := fun hy => yNotAllowed (inst.allowed_covariates y hy)
  obtain ⟨xOutC, zOutC, visited, arrival, walk, _⟩ := inst.correlated
  have xOut : ¬ W x := given_member_false.mp xOutC
  have zOut : ¬ W z := given_member_false.mp zOutC
  have xOut' : (given Gc (drop W w0)).member x = false := given_member_false.mpr fun h => xOut h.1
  have allowed' : ∀ u, drop W w0 u → allowed u := fun u h => inst.allowed_covariates u h.1
  rcases split_first_inactive sub walk with whole | ⟨c, front, back, first, active, inactive, last⟩
  · -- The instrument survives without `w0`.
    refine ⟨z, w0, hw0, .inl rfl, allowed', ?_, ?_⟩
    · exact dConnected_of_walk whole xOut' (given_member_false.mpr fun h => zOut h.1)
    · apply separated_drop inst.separated yOut zOut
      rintro t (rfl | rfl | ⟨ht, ne⟩) anc
      · exact w0Far (.inl anc)
      · exact w0Far (.inr anc)
      · exact noneBelow t ht (directed_of_ancestor_ne anc (Ne.symm ne))
  · -- The first collider that loses its activation lies above `w0` only.
    obtain ⟨w, hw, cw⟩ := given_activated_iff.mp active
    have only : ∀ t, Ancestor Gc c t → W t → t = w0 := by
      intro t anc ht
      apply Classical.byContradiction
      intro ne
      exact given_activated_false.mp inactive ⟨t, ⟨ht, ne⟩, anc⟩
    have cw0 : Ancestor Gc c w0 := (only w cw hw) ▸ cw
    have w0Out' : (given Gc (drop W w0)).member w0 = false :=
      given_member_false.mpr fun h => h.2 rfl
    refine ⟨w0, w0, hw0, .inr rfl, allowed', ?_, ?_⟩
    · -- (a) for the new instrument `w0`.
      have toW0 : ∃ vs, ActiveWalk (given Gc (drop W w0)) (c, .down) vs (w0, .down) := by
        rcases cw0 with same | path
        · exact ⟨[], same ▸ .nil _⟩
        · obtain ⟨_, vs, down⟩ := descend inactive path .down
          exact ⟨vs, down⟩
      obtain ⟨vs, down⟩ := toW0
      exact dConnected_of_walk (walk_append first down) xOut' w0Out'
    · -- (b) for the new instrument `w0`.
      rintro ⟨yOut', _, tau, tauArrival, tauWalk, tauNodup⟩
      cases tauArrival with
      | up =>
        rcases upward_end tauWalk rfl with anc | act
        · exact w0Far (.inl anc)
        · obtain ⟨u, ⟨hu, ne⟩, anc⟩ := given_activated_iff.mp act
          exact noneBelow u hu (directed_of_ancestor_ne anc (Ne.symm ne))
      | down =>
        have tauW := lift_walk_to_dropped tauWalk tauNodup rfl
        have yOutW : (given Gc W).member y = false := given_member_false.mpr yOut
        by_cases same : c = w0
        · exact inst.separated (dConnected_of_walk (walk_append tauW (same ▸ last)) yOutW zOutC)
        · have path : Gc.DirectedWalk c w0 := directed_of_ancestor_ne cw0 same
          obtain ⟨_, upWalk⟩ := ascend hw0 path only
          have cOutW : (given Gc W).member c = false :=
            given_member_false.mpr fun h => same (only c (.inl rfl) h)
          obtain ⟨⟨t', d'⟩, endpoint, back'⟩ := rebase_up last cOutW
          change t' = z at endpoint
          subst endpoint
          exact inst.separated
            (dConnected_of_walk (walk_append (walk_append tauW upWalk) back') yOutW zOutC)

/-- The induction behind Theorem 3.4, inside `Gᶜ`. The new instrument is the old one
or a covariate, and the new covariates are a subset of the old ones. -/
theorem exists_ancestral_in {Gc : DAG n} {allowed : Fin n → Prop} {x y : Fin n}
    (yNotAllowed : ¬ allowed y) (k : Nat) :
    ∀ (z : Fin n) (W : Fin n → Prop), size W = k → InstrumentIn Gc allowed x y z W →
      ∃ z' W', InstrumentIn Gc allowed x y z' W' ∧
        (∀ v, W' v → Ancestor Gc v y ∨ Ancestor Gc v z') ∧ (z' = z ∨ W z') ∧
        ∀ v, W' v → W v := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro z W sized inst
    by_cases ancestral : ∀ v, W v → Ancestor Gc v y ∨ Ancestor Gc v z
    · exact ⟨z, W, inst, ancestral, .inl rfl, fun _ h => h⟩
    obtain ⟨z₁, w0, hw0, which₁, inst₁⟩ := drop_far_covariate yNotAllowed inst ancestral
    obtain ⟨z', W', inst', anc', which, subset⟩ :=
      ih (size (drop W w0)) (sized ▸ size_drop_lt hw0) z₁ (drop W w0) rfl inst₁
    refine ⟨z', W', inst', anc', ?_, fun u h => (subset u h).1⟩
    rcases which with same | inDropped
    · rcases which₁ with same₁ | same₁
      · exact .inl (same.trans same₁)
      · exact .inr (same.trans same₁ ▸ hw0)
    · exact .inr inDropped.1

/-- Theorem 3.4, forward direction with a witness: a conditional instrument yields an
ancestral instrument that is the old instrument or one of its covariates, with a
subset of the old covariates. -/
theorem exists_ancestral_of_conditional {G : DAG n} {measured : Fin n → Prop}
    {x y z : Fin n} {W : Fin n → Prop} (conditional : IsConditionalInstrument G measured x y z W) :
    ∃ z' W', IsAncestralInstrument G measured x y z' W' ∧ (z' = z ∨ W z') ∧ ∀ v, W' v → W v := by
  let allowed : Fin n → Prop := fun v => measured v ∧ ¬ Ancestor G y v
  have inside : InstrumentIn (G.deleteArrow x y) allowed x y z W :=
    ⟨fun v h => ⟨conditional.measured_covariates v h, conditional.nondescendant v h⟩,
      (correlated_deleteArrow_iff conditional.nondescendant conditional.separated).mp
        conditional.correlated,
      conditional.separated⟩
  obtain ⟨z', W', inst, anc, which, subset⟩ :=
    exists_ancestral_in (allowed := allowed) (fun h => h.2 (.inl rfl)) (size W) z W rfl inside
  have nondescendant : ∀ v, W' v → ¬ Ancestor G y v := fun v h => (inst.allowed_covariates v h).2
  have xOut : ¬ W x := given_member_false.mp conditional.correlated.1
  have distinct : z' ≠ x := by
    intro same
    rcases which with same' | inW
    · exact conditional.ne_treatment (same'.symm.trans same)
    · exact xOut (same ▸ inW)
  exact ⟨z', W', ⟨⟨conditional.arrow, distinct, fun v h => (inst.allowed_covariates v h).1,
    (correlated_deleteArrow_iff nondescendant inst.separated).mpr inst.correlated,
    inst.separated, nondescendant⟩, anc⟩, which, subset⟩

/-- Theorem 3.4. For an arrow `X → Y`, a conditional instrument exists exactly when an
ancestral instrument exists. -/
theorem conditional_instrument_exists_iff_ancestral {G : DAG n} {measured : Fin n → Prop}
    {x y : Fin n} :
    (∃ z W, IsConditionalInstrument G measured x y z W) ↔
      ∃ z W, IsAncestralInstrument G measured x y z W := by
  constructor
  · rintro ⟨z, W, conditional⟩
    obtain ⟨z', W', ancestral, _⟩ := exists_ancestral_of_conditional conditional
    exact ⟨z', W', ancestral⟩
  · rintro ⟨z, W, ancestral⟩
    exact ⟨z, W, ancestral.conditional⟩

/-- The same equivalence for measured instruments. -/
theorem measured_conditional_instrument_exists_iff_ancestral {G : DAG n}
    {measured : Fin n → Prop} {x y : Fin n} :
    (∃ z W, measured z ∧ IsConditionalInstrument G measured x y z W) ↔
      ∃ z W, measured z ∧ IsAncestralInstrument G measured x y z W := by
  constructor
  · rintro ⟨z, W, hz, conditional⟩
    obtain ⟨z', W', ancestral, which, _⟩ := exists_ancestral_of_conditional conditional
    refine ⟨z', W', ?_, ancestral⟩
    rcases which with same | inW
    · exact same ▸ hz
    · exact conditional.measured_covariates z' inW
  · rintro ⟨z, W, hz, ancestral⟩
    exact ⟨z, W, hz, ancestral.conditional⟩

end

end OpenCausalScience.Papers.VanDerZanderEtAl2015.ConditionalInstrument
