module
public import OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
public import OpenCausalScience.Graph.Moralization

/-! # Open paths as vertex sequences

Path infrastructure for Theorem 4.1 of Nandy, Hauser and Maathuis,
*High-dimensional consistency in score-based and hybrid structure learning*,
Ann. Statist. 46(6A), 2018, [arXiv:1507.02608v6](https://arxiv.org/abs/1507.02608v6).
The proof in Section 9.1 of the supplement cuts, reverses and joins
d-connecting paths. Here a path is a function from positions `0, …, m` to
vertices. A position is a collider when both neighbouring arrows point into
it, and a path is open given `C` when every interior collider has a
descendant in `C` and every other vertex avoids `C`. Open paths give the
Bayes-ball d-connection of `KimEtAl2026.BayesBallCorrectness`, and every
d-connection has an open path without repeated vertices.
-/

namespace OpenCausalScience.Papers.NandyEtAl2018.OpenPaths

open KimEtAl2026.BayesBall KimEtAl2026.BayesBallCorrectness
open VermaPearl1990.DAGEquivalence
open Moralization

@[expose] public section

variable {n : Nat}

/-- Consecutive vertices on positions `0, …, m` are adjacent. -/
def Linked (G : DAG n) (p : Nat → Fin n) (m : Nat) : Prop :=
  ∀ s, s < m → Adjacent G (p s) (p (s + 1))

/-- Distinct positions in `0, …, m` carry distinct vertices. -/
def Injective (p : Nat → Fin n) (m : Nat) : Prop :=
  ∀ s t, s ≤ m → t ≤ m → p s = p t → s = t

/-- Both neighbouring arrows point into position `s`. -/
def ColliderAt (G : DAG n) (p : Nat → Fin n) (s : Nat) : Prop :=
  G.edge (p (s - 1)) (p s) = true ∧ G.edge (p (s + 1)) (p s) = true

/-- The path on positions `0, …, m` is open given `C`. -/
def OpenGiven (G : DAG n) (C : Fin n → Bool) (p : Nat → Fin n) (m : Nat) : Prop :=
  C (p 0) = false ∧ C (p m) = false ∧
    ∀ s, 0 < s → s < m →
      (ColliderAt G p s → ∃ w, C w = true ∧ Ancestor G (p s) w) ∧
        (¬ ColliderAt G p s → C (p s) = false)

theorem edge_asymm {G : DAG n} {u v : Fin n} (forward : G.edge u v = true) :
    G.edge v u = false :=
  Bool.eq_false_iff.mpr fun back => G.no_directed_cycle u (.extend (.single forward) back)

theorem edge_irrefl (G : DAG n) (v : Fin n) : G.edge v v = false :=
  Bool.eq_false_iff.mpr fun loop => G.no_directed_cycle v (.single loop)

private theorem activated_iff {G : DAG n} (C : Fin n → Bool) (u : Fin n) :
    (Conditioning.ofPredicate G C).activated u = true ↔ ∃ w, C w = true ∧ Ancestor G u w := by
  rw [Conditioning.activated, Bool.or_eq_true_iff,
    (Conditioning.ofPredicate G C).descendant_spec]
  constructor
  · rintro (here | ⟨w, hw, path⟩)
    · exact ⟨u, here, .inl rfl⟩
    · exact ⟨w, hw, .inr path⟩
  · rintro ⟨w, hw, rfl | path⟩
    · exact .inl hw
    · exact .inr ⟨w, hw, path⟩

/-! ### From active walks to open paths -/

private def walkVertex (start : Fin n) (visited : List (Fin n)) (final : Fin n) (s : Nat) :
    Fin n :=
  (start :: visited).getD s final

private def TurnRule {G : DAG n} (C : Conditioning G) (p : Nat → Fin n) (s : Nat) : Prop :=
  (ColliderAt G p s → C.activated (p s) = true) ∧ (¬ ColliderAt G p s → C.member (p s) = false)

private def StartRule {G : DAG n} (C : Conditioning G) (arrival : Direction)
    (p : Nat → Fin n) : Prop :=
  (arrival = .down ∧ G.edge (p 1) (p 0) = true → C.activated (p 0) = true) ∧
    (¬ (arrival = .down ∧ G.edge (p 1) (p 0) = true) → C.member (p 0) = false)

private theorem move_facts {G : DAG n} {u v : Fin n} {d d' : Direction}
    (move : Move G (u, d) (v, d')) :
    (d' = .down ↔ G.edge u v = true) ∧ (d' = .up ↔ G.edge v u = true) ∧ Adjacent G u v := by
  cases d' with
  | up =>
    have e : G.edge v u = true := move
    have ne : G.edge u v = false := edge_asymm e
    refine ⟨⟨(fun h => nomatch h), fun h => ?_⟩, ⟨fun _ => e, fun _ => rfl⟩, .inr e⟩
    rw [ne] at h
    cases h
  | down =>
    have e : G.edge u v = true := move
    have ne : G.edge v u = false := edge_asymm e
    refine ⟨⟨fun _ => e, fun _ => rfl⟩, ⟨(fun h => nomatch h), fun h => ?_⟩, .inl e⟩
    rw [ne] at h
    cases h

private theorem collider_succ_iff {G : DAG n} {p q : Nat → Fin n}
    (shift : ∀ t, p (t + 1) = q t) {s : Nat} (hs : 0 < s) :
    ColliderAt G p (s + 1) ↔ ColliderAt G q s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  unfold ColliderAt
  simp only [Nat.add_sub_cancel, shift]

private theorem walk_function {G : DAG n} {C : Conditioning G}
    {start final : State (Fin n)} {visited : List (Fin n)}
    (walk : ActiveWalk C start visited final) :
    walkVertex start.1 visited final.1 visited.length = final.1 ∧
      (∀ s, s < visited.length → Adjacent G (walkVertex start.1 visited final.1 s)
        (walkVertex start.1 visited final.1 (s + 1))) ∧
      (∀ s, 0 < s → s < visited.length → TurnRule C (walkVertex start.1 visited final.1) s) ∧
      (0 < visited.length → StartRule C start.2 (walkVertex start.1 visited final.1)) := by
  induction walk with
  | nil state =>
    refine ⟨by simp [walkVertex], fun s h => absurd h (Nat.not_lt_zero _),
      fun s _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
  | @cons start next final visited step _ ih =>
    obtain ⟨last, adjacent, turns, startRule⟩ := ih
    rcases start with ⟨u, d⟩
    rcases next with ⟨v, d'⟩
    obtain ⟨downIff, upIff, adj⟩ := move_facts step.1
    have shift : ∀ t, walkVertex u (v :: visited) final.1 (t + 1) =
        walkVertex v visited final.1 t := by
      intro t
      simp [walkVertex]
    have zero : walkVertex u (v :: visited) final.1 0 = u := by simp [walkVertex]
    have zero' : walkVertex v visited final.1 0 = v := by simp [walkVertex]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      rw [shift]
      exact last
    · intro s hs
      cases s with
      | zero =>
        rw [zero, shift, zero']
        exact adj
      | succ s =>
        rw [shift, shift]
        exact adjacent s (by simp at hs; omega)
    · intro s s0 hs
      cases s with
      | zero => omega
      | succ s =>
        cases s with
        | zero =>
          have pos : 0 < visited.length := by simp at hs; omega
          obtain ⟨activeRule, memberRule⟩ := startRule pos
          have iff : ColliderAt G (walkVertex u (v :: visited) final.1) 1 ↔
              (d' = .down ∧ G.edge (walkVertex v visited final.1 1)
                (walkVertex v visited final.1 0) = true) := by
            unfold ColliderAt
            simp only [Nat.sub_self]
            rw [zero, shift, shift, zero', downIff]
          constructor
          · intro col
            rw [shift]
            exact activeRule (iff.mp col)
          · intro col
            rw [shift]
            exact memberRule (fun h => col (iff.mpr h))
        | succ s =>
          obtain ⟨activeRule, memberRule⟩ := turns (s + 1) (by omega) (by simp at hs; omega)
          have iff := collider_succ_iff (G := G) shift (s := s + 1) (by omega)
          constructor
          · intro col
            rw [shift]
            exact activeRule (iff.mp col)
          · intro col
            rw [shift]
            exact memberRule (fun h => col (iff.mpr h))
    · intro _
      have turn := step.2
      have iff : (d = .down ∧ G.edge (walkVertex u (v :: visited) final.1 1)
          (walkVertex u (v :: visited) final.1 0) = true) ↔ (d = .down ∧ d' = .up) := by
        rw [zero, shift, zero', upIff]
      constructor
      · intro h
        have h' := iff.mp h
        simp only [OpenTurn, h', and_self, ite_true] at turn
        rw [zero]
        exact turn
      · intro h
        have h' : ¬ (d = .down ∧ d' = .up) := fun h'' => h (iff.mpr h'')
        simp only [OpenTurn] at turn
        rw [ite_eq_right h'] at turn
        rw [zero]
        exact turn

/-- Every d-connection is witnessed by an open path without repeated vertices. -/
theorem exists_open_path {G : DAG n} {C : Fin n → Bool} {x y : Fin n}
    (connected : DConnected (Conditioning.ofPredicate G C) x y) :
    ∃ (p : Nat → Fin n) (m : Nat), p 0 = x ∧ p m = y ∧ Injective p m ∧ Linked G p m ∧
      OpenGiven G C p m := by
  obtain ⟨xOut, yOut, visited, arrival, walk, nodup⟩ := connected
  obtain ⟨last, adjacent, turns, _⟩ := walk_function walk
  refine ⟨walkVertex x visited y, visited.length, by simp [walkVertex], last, ?_, adjacent, ?_⟩
  · intro s t hs ht same
    exact (List.Nodup.getD_inj (by simp; omega) (by simp; omega) nodup).mp same
  · refine ⟨by simp only [walkVertex, List.getD_cons_zero]; exact xOut, by rw [last]; exact yOut,
    fun s s0 hs => ?_⟩
    obtain ⟨activeRule, memberRule⟩ := turns s s0 hs
    exact ⟨fun col => (activated_iff C _).mp (activeRule col), memberRule⟩

/-! ### From open paths to d-connection -/

private def arrivalAt (G : DAG n) (p : Nat → Fin n) (s : Nat) : Direction :=
  if s = 0 then .up else if G.edge (p (s - 1)) (p s) = true then .down else .up

/-- An open path, possibly with repeated vertices, gives a d-connection. -/
theorem dConnected_of_open {G : DAG n} {C : Fin n → Bool} {p : Nat → Fin n} {m : Nat}
    (linked : Linked G p m) (opened : OpenGiven G C p m) :
    DConnected (Conditioning.ofPredicate G C) (p 0) (p m) := by
  obtain ⟨startOut, endOut, inner⟩ := opened
  have walks : ∀ k s, s + k = m → ∃ visited,
      ActiveWalk (Conditioning.ofPredicate G C) (p s, arrivalAt G p s) visited
        (p m, arrivalAt G p m) := by
    intro k
    induction k with
    | zero =>
      intro s h
      simp only [Nat.add_zero] at h
      subst h
      exact ⟨[], .nil _⟩
    | succ k ih =>
      intro s h
      obtain ⟨visited, tail⟩ := ih (s + 1) (by omega)
      have adj := linked s (by omega)
      refine ⟨_, .cons ⟨?_, ?_⟩ tail⟩
      · by_cases e : G.edge (p s) (p (s + 1)) = true
        · have down : arrivalAt G p (s + 1) = .down := by simp [arrivalAt, e]
          show Move G (p s, arrivalAt G p s) (p (s + 1), arrivalAt G p (s + 1))
          rw [down]
          exact e
        · have up : arrivalAt G p (s + 1) = .up := by simp [arrivalAt, e]
          show Move G (p s, arrivalAt G p s) (p (s + 1), arrivalAt G p (s + 1))
          rw [up]
          exact adj.resolve_left e
      · rcases Nat.eq_zero_or_pos s with rfl | pos
        · unfold OpenTurn
          rw [ite_eq_right (by simp [arrivalAt])]
          exact startOut
        · obtain ⟨activeRule, memberRule⟩ := inner s pos (by omega)
          have downIff : arrivalAt G p s = .down ↔ G.edge (p (s - 1)) (p s) = true := by
            unfold arrivalAt
            rw [ite_eq_right (by omega)]
            split <;> simp_all
          have upIff : arrivalAt G p (s + 1) = .up ↔ G.edge (p (s + 1)) (p s) = true := by
            unfold arrivalAt
            rw [ite_eq_right (by omega)]
            simp only [Nat.add_sub_cancel]
            by_cases e : G.edge (p s) (p (s + 1)) = true
            · rw [ite_eq_left e]
              simp [edge_asymm e]
            · rw [ite_eq_right e]
              simp [adj.resolve_left e]
          have iff : (arrivalAt G p s = .down ∧ arrivalAt G p (s + 1) = .up) ↔
              ColliderAt G p s := by
            rw [downIff, upIff]
            rfl
          unfold OpenTurn
          split
          · rename_i h
            exact (activated_iff C _).mpr (activeRule (iff.mp h))
          · rename_i h
            exact memberRule (fun col => h (iff.mpr col))
  obtain ⟨visited, walk⟩ := walks m 0 (by omega)
  have start : arrivalAt G p 0 = .up := by simp [arrivalAt]
  rw [start] at walk
  obtain ⟨shorter, last, simple, same, nodup, _⟩ := walk.to_simple
  rcases last with ⟨v, dir⟩
  change v = p m at same
  subst same
  exact ⟨startOut, endOut, shorter, dir, simple, nodup⟩

/-! ### Reversal, restriction and joining -/

theorem linked_reverse {G : DAG n} {p : Nat → Fin n} {m : Nat} (linked : Linked G p m) :
    Linked G (fun t => p (m - t)) m := by
  intro s hs
  have e : m - s = m - (s + 1) + 1 := by omega
  have adj := linked (m - (s + 1)) (by omega)
  show Adjacent G (p (m - s)) (p (m - (s + 1)))
  rw [e]
  exact Or.symm adj

theorem injective_reverse {p : Nat → Fin n} {m : Nat} (injective : Injective p m) :
    Injective (fun t => p (m - t)) m := by
  intro s t hs ht same
  have := injective (m - s) (m - t) (by omega) (by omega) same
  omega

theorem collider_reverse_iff {G : DAG n} {p : Nat → Fin n} {m t : Nat}
    (h0 : 0 < t) (hm : t < m) :
    ColliderAt G (fun u => p (m - u)) t ↔ ColliderAt G p (m - t) := by
  have e1 : m - (t - 1) = m - t + 1 := by omega
  have e2 : m - (t + 1) = m - t - 1 := by omega
  show G.edge (p (m - (t - 1))) (p (m - t)) = true ∧
      G.edge (p (m - (t + 1))) (p (m - t)) = true ↔
    G.edge (p (m - t - 1)) (p (m - t)) = true ∧ G.edge (p (m - t + 1)) (p (m - t)) = true
  rw [e1, e2]
  exact And.comm

theorem open_reverse {G : DAG n} {C : Fin n → Bool} {p : Nat → Fin n} {m : Nat}
    (opened : OpenGiven G C p m) : OpenGiven G C (fun t => p (m - t)) m := by
  obtain ⟨first, last, inner⟩ := opened
  refine ⟨by simpa using last, by simpa using first, fun t h0 hm => ?_⟩
  obtain ⟨activeRule, memberRule⟩ := inner (m - t) (by omega) (by omega)
  rw [collider_reverse_iff h0 hm]
  exact ⟨activeRule, memberRule⟩

theorem linked_shift {G : DAG n} {p : Nat → Fin n} {m a c : Nat} (linked : Linked G p m)
    (cm : c ≤ m) : Linked G (fun t => p (a + t)) (c - a) := by
  intro s hs
  have adj := linked (a + s) (by omega)
  simpa [Nat.add_assoc] using adj

theorem injective_shift {p : Nat → Fin n} {m a c : Nat} (injective : Injective p m)
    (ac : a ≤ c) (cm : c ≤ m) : Injective (fun t => p (a + t)) (c - a) := by
  intro s t hs ht same
  have := injective (a + s) (a + t) (by omega) (by omega) same
  omega

theorem collider_shift_iff {G : DAG n} {p : Nat → Fin n} {a t : Nat} (h0 : 0 < t) :
    ColliderAt G (fun u => p (a + u)) t ↔ ColliderAt G p (a + t) := by
  have e1 : a + (t - 1) = a + t - 1 := by omega
  have e2 : a + (t + 1) = a + t + 1 := by omega
  show G.edge (p (a + (t - 1))) (p (a + t)) = true ∧
      G.edge (p (a + (t + 1))) (p (a + t)) = true ↔ _
  rw [e1, e2]
  rfl

theorem open_shift {G : DAG n} {C : Fin n → Bool} {p : Nat → Fin n} {a c : Nat} (ac : a ≤ c)
    (left : C (p a) = false) (right : C (p c) = false)
    (inner : ∀ s, a < s → s < c →
      (ColliderAt G p s → ∃ w, C w = true ∧ Ancestor G (p s) w) ∧
        (¬ ColliderAt G p s → C (p s) = false)) :
    OpenGiven G C (fun t => p (a + t)) (c - a) := by
  have e : a + (c - a) = c := by omega
  refine ⟨by simpa using left, ?_, fun t h0 hm => ?_⟩
  · show C (p (a + (c - a))) = false
    rw [e]
    exact right
  · rw [collider_shift_iff h0]
    exact inner (a + t) (by omega) (by omega)

/-- The path `A` on `0, …, la` followed by the path `B`. -/
def joinPath (A : Nat → Fin n) (la : Nat) (B : Nat → Fin n) (t : Nat) : Fin n :=
  if t ≤ la then A t else B (t - la)

theorem joinPath_left {A B : Nat → Fin n} {la t : Nat} (h : t ≤ la) :
    joinPath A la B t = A t :=
  ite_eq_left h

theorem joinPath_right {A B : Nat → Fin n} {la t : Nat} (meet : A la = B 0) (h : la ≤ t) :
    joinPath A la B t = B (t - la) := by
  unfold joinPath
  split
  · have same : t = la := by omega
    subst same
    simp [meet]
  · rfl

theorem linked_join {G : DAG n} {A B : Nat → Fin n} {la lb : Nat} (meet : A la = B 0)
    (linkedA : Linked G A la) (linkedB : Linked G B lb) :
    Linked G (joinPath A la B) (la + lb) := by
  intro s hs
  by_cases left : s + 1 ≤ la
  · rw [joinPath_left (by omega), joinPath_left left]
    exact linkedA s (by omega)
  · rw [joinPath_right meet (by omega), joinPath_right meet (by omega)]
    have e : s + 1 - la = s - la + 1 := by omega
    rw [e]
    exact linkedB (s - la) (by omega)

theorem injective_join {A B : Nat → Fin n} {la lb : Nat} (meet : A la = B 0)
    (injA : Injective A la) (injB : Injective B lb)
    (cross : ∀ s t, s ≤ la → t ≤ lb → A s = B t → s = la ∧ t = 0) :
    Injective (joinPath A la B) (la + lb) := by
  intro x y hx hy same
  by_cases xl : x ≤ la
  · by_cases yl : y ≤ la
    · rw [joinPath_left xl, joinPath_left yl] at same
      exact injA x y xl yl same
    · rw [joinPath_left xl, joinPath_right meet (by omega)] at same
      have := cross x (y - la) xl (by omega) same
      omega
  · by_cases yl : y ≤ la
    · rw [joinPath_right meet (by omega), joinPath_left yl] at same
      have := cross y (x - la) yl (by omega) same.symm
      omega
    · rw [joinPath_right meet (by omega), joinPath_right meet (by omega)] at same
      have := injB (x - la) (y - la) (by omega) (by omega) same
      omega

theorem collider_join_left {G : DAG n} {A B : Nat → Fin n} {la t : Nat} (ht : t < la) :
    ColliderAt G (joinPath A la B) t ↔ ColliderAt G A t := by
  unfold ColliderAt
  rw [joinPath_left (by omega : t - 1 ≤ la), joinPath_left (by omega : t ≤ la),
    joinPath_left (by omega : t + 1 ≤ la)]

theorem collider_join_meet {G : DAG n} {A B : Nat → Fin n} {la : Nat} (meet : A la = B 0) :
    ColliderAt G (joinPath A la B) la ↔
      G.edge (A (la - 1)) (A la) = true ∧ G.edge (B 1) (A la) = true := by
  unfold ColliderAt
  rw [joinPath_left (by omega : la - 1 ≤ la), joinPath_left (Nat.le_refl la),
    joinPath_right meet (by omega : la ≤ la + 1)]
  simp

theorem collider_join_right {G : DAG n} {A B : Nat → Fin n} {la t : Nat} (meet : A la = B 0)
    (ht : la < t) : ColliderAt G (joinPath A la B) t ↔ ColliderAt G B (t - la) := by
  unfold ColliderAt
  rw [joinPath_right meet (by omega : la ≤ t - 1), joinPath_right meet (by omega : la ≤ t),
    joinPath_right meet (by omega : la ≤ t + 1)]
  have e1 : t - 1 - la = t - la - 1 := by omega
  have e2 : t + 1 - la = t - la + 1 := by omega
  rw [e1, e2]

/-! ### Directed paths -/

theorem exists_directed_sequence {G : DAG n} {u w : Fin n} (ancestor : Ancestor G u w) :
    ∃ (d : Nat → Fin n) (l : Nat), d 0 = u ∧ d l = w ∧
      ∀ j, j < l → G.edge (d j) (d (j + 1)) = true := by
  rcases ancestor with rfl | walk
  · exact ⟨fun _ => u, 0, rfl, rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  · induction walk with
    | @single b e =>
      refine ⟨fun j => if j = 0 then u else b, 1, by simp, by simp, fun j hj => ?_⟩
      have j0 : j = 0 := by omega
      subst j0
      simpa using e
    | @extend b c _ e ih =>
      obtain ⟨d, l, d0, dl, step⟩ := ih
      refine ⟨fun j => if j ≤ l then d j else c, l + 1, by simp [d0],
        by simp [show ¬ (l + 1 ≤ l) by omega], fun j hj => ?_⟩
      by_cases hjl : j < l
      · simp only [show j ≤ l by omega, show j + 1 ≤ l by omega, ite_true]
        exact step j hjl
      · have jl : j = l := by omega
        subst jl
        simp only [Nat.le_refl, ite_true, show ¬ (j + 1 ≤ j) by omega, ite_false, dl]
        exact e

theorem directed_sequence_walk {G : DAG n} {d : Nat → Fin n} {l : Nat}
    (step : ∀ j, j < l → G.edge (d j) (d (j + 1)) = true) :
    ∀ i j, i < j → j ≤ l → G.DirectedWalk (d i) (d j) := by
  intro i j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hij hj
    by_cases same : i = j
    · subst same
      exact .single (step i (by omega))
    · exact .extend (ih (by omega) (by omega)) (step j (by omega))

theorem directed_sequence_ancestor {G : DAG n} {d : Nat → Fin n} {l : Nat}
    (step : ∀ j, j < l → G.edge (d j) (d (j + 1)) = true) :
    ∀ j, j ≤ l → Ancestor G (d 0) (d j) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact .inl rfl
  · exact .inr (directed_sequence_walk step 0 j pos hj)

theorem directed_sequence_injective {G : DAG n} {d : Nat → Fin n} {l : Nat}
    (step : ∀ j, j < l → G.edge (d j) (d (j + 1)) = true) : Injective d l := by
  intro s t hs ht same
  rcases Nat.lt_trichotomy s t with lt | eq | gt
  · have walk := directed_sequence_walk step s t lt ht
    rw [same] at walk
    exact absurd walk (G.no_directed_cycle _)
  · exact eq
  · have walk := directed_sequence_walk step t s gt hs
    rw [same] at walk
    exact absurd walk (G.no_directed_cycle _)

/-! ### Counting colliders -/

/-- The vertices at the interior colliders of the path. -/
def colliderMask (G : DAG n) (p : Nat → Fin n) (m : Nat) (v : Fin n) : Bool :=
  (List.range m).any fun s =>
    decide (0 < s) && (p s == v) && G.edge (p (s - 1)) (p s) && G.edge (p (s + 1)) (p s)

/-- The number of collider vertices on the path. -/
def colliderCount (G : DAG n) (p : Nat → Fin n) (m : Nat) : Nat :=
  (List.finRange n).countP (colliderMask G p m)

theorem colliderMask_iff {G : DAG n} {p : Nat → Fin n} {m : Nat} {v : Fin n} :
    colliderMask G p m v = true ↔ ∃ s, 0 < s ∧ s < m ∧ p s = v ∧ ColliderAt G p s := by
  simp only [colliderMask, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, ColliderAt]
  constructor
  · rintro ⟨s, hs, ⟨⟨h0, hv⟩, e1⟩, e2⟩
    exact ⟨s, h0, hs, hv, e1, e2⟩
  · rintro ⟨s, h0, hs, hv, e1, e2⟩
    exact ⟨s, hs, ⟨⟨h0, hv⟩, e1⟩, e2⟩

private theorem countP_le_of_imp {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) : l.countP p ≤ l.countP q :=
  List.countP_mono_left (fun x _ hx => h x hx)

private theorem countP_lt_of_imp {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) {a : α} (mem : a ∈ l) (qa : q a = true)
    (pa : p a = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have le := countP_le_of_imp (l := l) h
      simp [qa, pa]
      omega
    · have lt := ih mem
      have head : (if p b = true then 1 else 0) ≤ (if q b = true then 1 else 0) := by
        by_cases pb : p b = true
        · simp [pb, h b pb]
        · simp [pb]
      omega

theorem colliderCount_le {G : DAG n} {p q : Nat → Fin n} {m k : Nat}
    (sub : ∀ v, colliderMask G q k v = true → colliderMask G p m v = true) :
    colliderCount G q k ≤ colliderCount G p m :=
  countP_le_of_imp sub

theorem colliderCount_lt {G : DAG n} {p q : Nat → Fin n} {m k : Nat}
    (sub : ∀ v, colliderMask G q k v = true → colliderMask G p m v = true) {v : Fin n}
    (inP : colliderMask G p m v = true) (notQ : colliderMask G q k v = false) :
    colliderCount G q k < colliderCount G p m :=
  countP_lt_of_imp sub (List.mem_finRange v) inP notQ

theorem colliderCount_reverse {G : DAG n} {p : Nat → Fin n} {m : Nat} :
    colliderCount G (fun t => p (m - t)) m = colliderCount G p m := by
  apply Nat.le_antisymm
  · apply colliderCount_le
    intro v hv
    obtain ⟨s, s0, sm, rfl, col⟩ := colliderMask_iff.mp hv
    exact colliderMask_iff.mpr ⟨m - s, by omega, by omega, rfl,
      (collider_reverse_iff s0 sm).mp col⟩
  · apply colliderCount_le
    intro v hv
    obtain ⟨s, s0, sm, rfl, col⟩ := colliderMask_iff.mp hv
    have e : m - (m - s) = s := by omega
    refine colliderMask_iff.mpr ⟨m - s, by omega, by omega, by simp only [e], ?_⟩
    rw [collider_reverse_iff (by omega) (by omega), e]
    exact col

end

end OpenCausalScience.Papers.NandyEtAl2018.OpenPaths
