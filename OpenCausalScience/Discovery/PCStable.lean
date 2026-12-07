module
public import OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton

/-! # The PC adjacency search with an explicit processing order

Colombo and Maathuis, *Order-Independent Constraint-Based Causal Structure
Learning*, JMLR 15 (2014) 3921–3962,
[Algorithm 3.2](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=6),
[Algorithm 4.1](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=13)
and [Theorem 3](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=12).

A fixed Boolean table answers every conditional-independence query. It need
not come from a distribution or a graph, and it need not be symmetric. A
schedule fixes, for each level, the order of the ordered pairs and the order
of the candidate conditioning sets. For the ordered pair `(i, j)` the
candidates are the sets `S ⊆ adj(C, i) \ {i, j}` with `|S| = level`. PC-stable
takes `C` to be the graph frozen at the start of the level (Algorithm 4.1,
lines 5–7); the original step takes the current graph (Algorithm 3.2). A pair
is tested while its edge is present and the first separating candidate is
stored as its separating set.

The skeleton after every level of PC-stable is an order-free function of the
table (`stableRun_skeleton`). The stored separating sets are recorded at an
order-free level and hence have an order-free size, but the sets themselves
can depend on the schedule. Levels at or beyond `n - 1`, and levels after the
stopping rules of Algorithm 4.1 (line 18) and Algorithm 3.2 (line 15), change
nothing, so a stopped run equals a run of at least `n - 1` levels.
-/

namespace OpenCausalScience.Discovery.PCStable

open OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton (Oracle)

@[expose] public section

variable {n : Nat}

/-- Adjacency of an undirected graph on `Fin n`. -/
abbrev Skeleton (n : Nat) := Fin n → Fin n → Bool

/-- A set of vertices. -/
abbrev VertexSet (n : Nat) := Fin n → Bool

/-- The complete undirected graph of line 1 of Algorithms 3.2 and 4.1. -/
def complete : Skeleton n := fun x y => x != y

def card (S : VertexSet n) : Nat := (List.finRange n).countP S

def ofList (zs : List (Fin n)) : VertexSet n := fun v => zs.contains v

def toList (S : VertexSet n) : List (Fin n) := (List.finRange n).filter S

def Symmetric (C : Skeleton n) : Prop := ∀ x y, C x y = C y x

/-- `S ⊆ adj(C, i) \ {i, j}` and `|S| = level`. On a loop-free graph this is
the candidate set of lines 8 and 11 of Algorithms 3.2 and 4.1. -/
def Candidate (C : Skeleton n) (level : Nat) (i j : Fin n) (S : VertexSet n) : Prop :=
  (∀ v, S v = true → C i v = true ∧ v ≠ i ∧ v ≠ j) ∧ card S = level

def candidateTest (C : Skeleton n) (level : Nat) (i j : Fin n) (S : VertexSet n) : Bool :=
  (List.finRange n).all (fun v => !S v || (C i v && v != i && v != j)) && card S == level

theorem candidateTest_iff {C : Skeleton n} {level : Nat} {i j : Fin n} {S : VertexSet n} :
    candidateTest C level i j S = true ↔ Candidate C level i j S := by
  unfold candidateTest Candidate
  rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  refine and_congr_left fun _ => ⟨fun h v hv => ?_, fun h v _ => ?_⟩
  · have test := h v (List.mem_finRange v)
    simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at test
    exact ⟨test.1.1, test.1.2, test.2⟩
  · cases hS : S v with
    | false => rfl
    | true =>
      obtain ⟨edge, ne_i, ne_j⟩ := h v hS
      simp [edge, ne_i, ne_j]

theorem Candidate.left_out {C : Skeleton n} {level : Nat} {i j : Fin n} {S : VertexSet n}
    (candidate : Candidate C level i j S) : S i = false :=
  Bool.eq_false_iff.mpr fun h => (candidate.1 i h).2.1 rfl

theorem Candidate.right_out {C : Skeleton n} {level : Nat} {i j : Fin n} {S : VertexSet n}
    (candidate : Candidate C level i j S) : S j = false :=
  Bool.eq_false_iff.mpr fun h => (candidate.1 j h).2.2 rfl

/-- The empty set is the only candidate at level `0`. -/
theorem candidate_empty (C : Skeleton n) (i j : Fin n) :
    Candidate C 0 i j (fun _ => false) := by
  refine ⟨fun _ h => ?_, ?_⟩
  · cases h
  · unfold card
    exact List.countP_eq_zero.mpr fun _ _ h => Bool.false_ne_true h

/-! ## Counting -/

theorem card_le_card {S T : VertexSet n} (sub : ∀ v, S v = true → T v = true) :
    card S ≤ card T :=
  List.countP_mono_left fun v _ h => sub v h

theorem card_eq_zero_iff {S : VertexSet n} : card S = 0 ↔ ∀ v, S v = false := by
  unfold card
  rw [List.countP_eq_zero]
  exact ⟨fun h v => Bool.eq_false_iff.mpr (h v (List.mem_finRange v)), fun h v _ => by simp [h v]⟩

/-- A set avoiding two distinct vertices has at most `n - 2` members. -/
theorem card_add_two_le {S : VertexSet n} {x y : Fin n} (distinct : x ≠ y)
    (xOut : S x = false) (yOut : S y = false) : card S + 2 ≤ n := by
  have total := List.length_eq_countP_add_countP S (l := List.finRange n)
  rw [List.length_finRange] at total
  have two : 2 ≤ (List.finRange n).countP (fun a => ¬ S a = true) := by
    rw [List.countP_eq_length_filter]
    have sub : [x, y] ⊆ (List.finRange n).filter (fun a => ¬ S a = true) := by
      intro v mem
      rcases List.mem_cons.mp mem with rfl | rest
      · simp [xOut]
      · rw [List.mem_singleton] at rest
        subst rest
        simp [yOut]
    have nodup : [x, y].Nodup := by simp [distinct]
    simpa using List.Nodup.length_le_of_subset nodup sub
  unfold card
  omega

/-- Two duplicate-free lists with the same members have the same length. -/
theorem length_eq_of_nodup_of_mem_iff {α : Type} {l₁ l₂ : List α} (d₁ : l₁.Nodup)
    (d₂ : l₂.Nodup) (same : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁.length = l₂.length :=
  ((List.perm_ext_iff_of_nodup d₁ d₂).mpr same).length_eq

theorem card_ofList {zs : List (Fin n)} (nodup : zs.Nodup) : card (ofList zs) = zs.length := by
  unfold card ofList
  rw [List.countP_eq_length_filter]
  apply length_eq_of_nodup_of_mem_iff ((List.nodup_finRange n).sublist List.filter_sublist) nodup
  intro v
  simp

/-! ## A canonical list of all vertex sets -/

def allSets : (n : Nat) → List (VertexSet n)
  | 0 => [fun _ => false]
  | n + 1 => (allSets n).flatMap fun tail =>
      [Fin.cases (motive := fun _ => Bool) false tail,
        Fin.cases (motive := fun _ => Bool) true tail]

theorem mem_allSets : ∀ {n : Nat} (S : VertexSet n), S ∈ allSets n
  | 0, S => by
    have empty : S = fun _ => false := funext fun v => Fin.elim0 v
    simp [allSets, empty]
  | n + 1, S => by
    have eq : Fin.cases (motive := fun _ => Bool) (S 0) (fun i : Fin n => S i.succ) = S := by
      funext v
      induction v using Fin.cases <;> rfl
    simp only [allSets, List.mem_flatMap]
    refine ⟨fun i : Fin n => S i.succ, mem_allSets _, ?_⟩
    cases h : S 0 with
    | false =>
      exact List.mem_cons.mpr (.inl (calc S = _ := eq.symm
        _ = _ := by rw [h]))
    | true =>
      exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (calc S = _ := eq.symm
        _ = _ := by rw [h]))

theorem allSets_nodup : ∀ (n : Nat), (allSets n).Nodup
  | 0 => by simp [allSets]
  | n + 1 => by
    have ih := allSets_nodup n
    unfold List.Nodup at ih ⊢
    rw [allSets, List.pairwise_flatMap]
    refine ⟨fun tail _ => ?_, ih.imp fun {a b} different x hx y hy same => ?_⟩
    · refine List.Pairwise.cons (fun y hy same => ?_)
        (List.Pairwise.cons (fun _ h => by cases h) .nil)
      rw [List.mem_singleton] at hy
      subst hy
      have := congrFun same 0
      simp at this
    · apply different
      funext i
      have tails := congrFun same i.succ
      rw [List.mem_cons, List.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simpa using tails

/-! ## Schedules, states and one level of tests -/

/-- An order of processing: per level and frozen graph, a list of ordered
pairs and, per pair, an enumeration of candidate conditioning sets. -/
structure Schedule (n : Nat) where
  pairs : Nat → Skeleton n → List (Fin n × Fin n)
  candidates : Nat → Skeleton n → Fin n → Fin n → List (VertexSet n)

/-- Every pair of the graph is listed, and the candidate enumeration lists
exactly the candidate sets, in any order and with any repetitions. -/
structure Schedule.Valid (σ : Schedule n) : Prop where
  covers : ∀ level C i j, C i j = true → (i, j) ∈ σ.pairs level C
  exact : ∀ level C i j S, S ∈ σ.candidates level C i j ↔ Candidate C level i j S

structure State (n : Nat) where
  skeleton : Skeleton n
  sepset : Fin n → Fin n → Option (VertexSet n)

def initial : State n := ⟨complete, fun _ _ => none⟩

/-- Delete the edge `i - j` and store `S` for both orders of the pair. -/
def removeEdge (s : State n) (i j : Fin n) (S : VertexSet n) : State n where
  skeleton x y := if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then false else s.skeleton x y
  sepset x y := if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then some S else s.sepset x y

/-- Lines 10–16 of Algorithm 4.1 for one ordered pair and a candidate list. -/
def testPair (table : Oracle n) (cands : List (VertexSet n)) (s : State n) (i j : Fin n) :
    State n :=
  if s.skeleton i j then
    match cands.find? (fun S => table i j S) with
    | some S => removeEdge s i j S
    | none => s
  else s

/-- Process the listed pairs in order. The candidate list may depend on the
current state. -/
def sweep (table : Oracle n) (cands : State n → Fin n → Fin n → List (VertexSet n)) :
    List (Fin n × Fin n) → State n → State n
  | [], s => s
  | p :: rest, s => sweep table cands rest (testPair table (cands s p.1 p.2) s p.1 p.2)

/-- One level of PC-stable: candidates come from the graph frozen at the
start of the level. -/
def stableLevel (table : Oracle n) (σ : Schedule n) (level : Nat) (s : State n) : State n :=
  sweep table (fun _ i j => σ.candidates level s.skeleton i j) (σ.pairs level s.skeleton) s

/-- One level of the original PC adjacency step: candidates come from the
current graph. -/
def liveLevel (table : Oracle n) (σ : Schedule n) (level : Nat) (s : State n) : State n :=
  sweep table (fun t i j => σ.candidates level t.skeleton i j) (σ.pairs level s.skeleton) s

/-- PC-stable after the levels `0, …, levels - 1`. -/
def stableRun (table : Oracle n) (σ : Schedule n) : Nat → State n
  | 0 => initial
  | levels + 1 => stableLevel table σ levels (stableRun table σ levels)

/-- The original PC adjacency step after the levels `0, …, levels - 1`. -/
def liveRun (table : Oracle n) (σ : Schedule n) : Nat → State n
  | 0 => initial
  | levels + 1 => liveLevel table σ levels (liveRun table σ levels)

/-! ## The order-free skeleton -/

def Separable (table : Oracle n) (C : Skeleton n) (level : Nat) (i j : Fin n) : Prop :=
  ∃ S, Candidate C level i j S ∧ table i j S = true

def separableTest (table : Oracle n) (C : Skeleton n) (level : Nat) (i j : Fin n) : Bool :=
  (allSets n).any fun S => candidateTest C level i j S && table i j S

theorem separableTest_iff {table : Oracle n} {C : Skeleton n} {level : Nat} {i j : Fin n} :
    separableTest table C level i j = true ↔ Separable table C level i j := by
  unfold separableTest Separable
  rw [List.any_eq_true]
  constructor
  · rintro ⟨S, _, test⟩
    rw [Bool.and_eq_true, candidateTest_iff] at test
    exact ⟨S, test⟩
  · rintro ⟨S, test⟩
    exact ⟨S, mem_allSets S, by rw [Bool.and_eq_true, candidateTest_iff]; exact test⟩

/-- The graph after one level, as a function of the frozen graph and the table. -/
def nextSkeleton (table : Oracle n) (level : Nat) (C : Skeleton n) : Skeleton n :=
  fun x y => C x y && !separableTest table C level x y && !separableTest table C level y x

/-- The order-free skeleton after the levels `0, …, levels - 1`. -/
def stableSkeleton (table : Oracle n) : Nat → Skeleton n
  | 0 => complete
  | levels + 1 => nextSkeleton table levels (stableSkeleton table levels)

theorem nextSkeleton_true_iff {table : Oracle n} {level : Nat} {C : Skeleton n} {x y : Fin n} :
    nextSkeleton table level C x y = true ↔
      C x y = true ∧ ¬ Separable table C level x y ∧ ¬ Separable table C level y x := by
  simp only [nextSkeleton, Bool.and_eq_true, Bool.not_eq_true', ← separableTest_iff]
  constructor
  · rintro ⟨⟨c, a⟩, b⟩
    exact ⟨c, by simp [a], by simp [b]⟩
  · rintro ⟨c, a, b⟩
    exact ⟨⟨c, Bool.eq_false_iff.mpr a⟩, Bool.eq_false_iff.mpr b⟩

theorem nextSkeleton_le {table : Oracle n} {level : Nat} {C : Skeleton n} {x y : Fin n}
    (h : nextSkeleton table level C x y = true) : C x y = true :=
  (nextSkeleton_true_iff.mp h).1

theorem nextSkeleton_symmetric {table : Oracle n} {level : Nat} {C : Skeleton n}
    (symm : Symmetric C) : Symmetric (nextSkeleton table level C) := by
  intro x y
  simp only [nextSkeleton, symm x y]
  cases C y x <;> cases separableTest table C level x y <;>
    cases separableTest table C level y x <;> rfl

theorem stableSkeleton_symmetric (table : Oracle n) :
    ∀ levels, Symmetric (stableSkeleton table levels)
  | 0 => fun x y => by simp only [stableSkeleton, complete]; exact bne_comm
  | levels + 1 => nextSkeleton_symmetric (stableSkeleton_symmetric table levels)

theorem stableSkeleton_antitone (table : Oracle n) {early late : Nat} (before : early ≤ late)
    {x y : Fin n} (present : stableSkeleton table late x y = true) :
    stableSkeleton table early x y = true := by
  induction late with
  | zero => rwa [Nat.eq_zero_of_le_zero before]
  | succ late ih =>
    by_cases same : early = late + 1
    · rwa [same]
    · exact ih (by omega) (nextSkeleton_le present)

theorem stableSkeleton_ne {table : Oracle n} {levels : Nat} {x y : Fin n}
    (present : stableSkeleton table levels x y = true) : x ≠ y := by
  have start := stableSkeleton_antitone table (Nat.zero_le levels) present
  simpa [stableSkeleton, complete] using start

/-! ## Facts about single tests and sweeps -/

theorem removeEdge_skeleton (s : State n) (i j : Fin n) (S : VertexSet n) (x y : Fin n) :
    (removeEdge s i j S).skeleton x y =
      if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then false else s.skeleton x y := rfl

theorem removeEdge_sepset (s : State n) (i j : Fin n) (S : VertexSet n) (x y : Fin n) :
    (removeEdge s i j S).sepset x y =
      if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then some S else s.sepset x y := rfl

/-- The three possible effects of testing one ordered pair. -/
theorem testPair_cases (table : Oracle n) (cands : List (VertexSet n)) (s : State n) (i j : Fin n) :
    (s.skeleton i j = false ∧ testPair table cands s i j = s) ∨
    (s.skeleton i j = true ∧ (∀ S ∈ cands, table i j S = false) ∧ testPair table cands s i j = s) ∨
    (s.skeleton i j = true ∧ ∃ S ∈ cands, table i j S = true ∧
      testPair table cands s i j = removeEdge s i j S) := by
  unfold testPair
  cases present : s.skeleton i j with
  | false => exact .inl ⟨rfl, rfl⟩
  | true =>
    cases found : cands.find? (fun S => table i j S) with
    | none =>
      refine .inr (.inl ⟨rfl, fun S mem => ?_, rfl⟩)
      exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp found S mem)
    | some S =>
      exact .inr (.inr ⟨rfl, S, List.mem_of_find?_eq_some found, List.find?_some found, rfl⟩)

theorem testPair_skeleton_le {table : Oracle n} {cands : List (VertexSet n)} {s : State n}
    {i j x y : Fin n} (h : (testPair table cands s i j).skeleton x y = true) :
    s.skeleton x y = true := by
  rcases testPair_cases table cands s i j with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, S, _, _, eq⟩
  · rwa [eq] at h
  · rwa [eq] at h
  · rw [eq, removeEdge_skeleton] at h
    split at h
    · cases h
    · exact h

theorem sweep_skeleton_le {table : Oracle n} {cands : State n → Fin n → Fin n → List (VertexSet n)}
    {ps : List (Fin n × Fin n)} {s : State n} {x y : Fin n}
    (h : (sweep table cands ps s).skeleton x y = true) : s.skeleton x y = true := by
  induction ps generalizing s with
  | nil => exact h
  | cons p rest ih => exact testPair_skeleton_le (ih h)

/-- An invariant preserved by every test of a sweep holds at its end. -/
theorem sweep_induction (P : State n → Prop) {table : Oracle n}
    {cands : State n → Fin n → Fin n → List (VertexSet n)} {ps : List (Fin n × Fin n)}
    (step : ∀ t p, p ∈ ps → P t → P (testPair table (cands t p.1 p.2) t p.1 p.2))
    {s : State n} (start : P s) : P (sweep table cands ps s) := by
  induction ps generalizing s with
  | nil => exact start
  | cons p rest ih =>
    exact ih (fun t q mem => step t q (List.mem_cons_of_mem _ mem))
      (step s p List.mem_cons_self start)

/-- A listed pair whose candidate list always contains a separating set when
the edge is present is absent after the sweep. -/
theorem sweep_removes (P : State n → Prop) {table : Oracle n}
    {cands : State n → Fin n → Fin n → List (VertexSet n)} {ps : List (Fin n × Fin n)}
    (step : ∀ t p, p ∈ ps → P t → P (testPair table (cands t p.1 p.2) t p.1 p.2))
    {i j : Fin n} (mem : (i, j) ∈ ps)
    (found : ∀ t, P t → t.skeleton i j = true → ∃ S ∈ cands t i j, table i j S = true)
    {s : State n} (start : P s) : (sweep table cands ps s).skeleton i j = false := by
  induction ps generalizing s with
  | nil => cases mem
  | cons p rest ih =>
    rcases List.mem_cons.mp mem with head | tail
    · subst head
      apply Bool.eq_false_iff.mpr
      intro present
      have kept : (testPair table (cands s i j) s i j).skeleton i j = true :=
        sweep_skeleton_le present
      rcases testPair_cases table (cands s i j) s i j with
        ⟨absent, eq⟩ | ⟨there, none, eq⟩ | ⟨_, S, _, _, eq⟩
      · rw [eq, absent] at kept
        cases kept
      · obtain ⟨S, inside, separating⟩ := found s start there
        rw [none S inside] at separating
        cases separating
      · rw [eq, removeEdge_skeleton] at kept
        simp at kept
    · exact ih (fun t q inside => step t q (List.mem_cons_of_mem _ inside)) tail
        (step s p List.mem_cons_self start)

theorem removeEdge_symmetric {s : State n} (symm : Symmetric s.skeleton) (i j : Fin n)
    (S : VertexSet n) : Symmetric (removeEdge s i j S).skeleton := by
  intro x y
  simp only [removeEdge_skeleton, symm x y]
  by_cases h : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
  · have h' : (y = i ∧ x = j) ∨ (y = j ∧ x = i) := by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inr ⟨b, a⟩
      · exact .inl ⟨b, a⟩
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ((y = i ∧ x = j) ∨ (y = j ∧ x = i)) := by
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact h (.inr ⟨b, a⟩)
      · exact h (.inl ⟨b, a⟩)
    rw [ite_eq_right h, ite_eq_right h']

theorem testPair_symmetric {table : Oracle n} {cands : List (VertexSet n)} {s : State n}
    (symm : Symmetric s.skeleton) (i j : Fin n) :
    Symmetric (testPair table cands s i j).skeleton := by
  rcases testPair_cases table cands s i j with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, S, _, _, eq⟩
  · rwa [eq]
  · rwa [eq]
  · rw [eq]
    exact removeEdge_symmetric symm i j S

/-! ## Theorem 3: the skeleton of PC-stable is order-free -/

/-- A processed pair whose frozen candidates separate `x` and `y` in one order. -/
private def Hit (table : Oracle n) (C : Skeleton n) (level : Nat)
    (done : List (Fin n × Fin n)) (x y : Fin n) : Prop :=
  ∃ p ∈ done, (p = (x, y) ∧ Separable table C level x y) ∨
    (p = (y, x) ∧ Separable table C level y x)

private theorem hit_append_iff {table : Oracle n} {C : Skeleton n} {level : Nat}
    {done : List (Fin n × Fin n)} {i j x y : Fin n} :
    Hit table C level (done ++ [(i, j)]) x y ↔ Hit table C level done x y ∨
      (((i, j) = (x, y) ∧ Separable table C level x y) ∨
        ((i, j) = (y, x) ∧ Separable table C level y x)) := by
  unfold Hit
  constructor
  · rintro ⟨p, mem, h⟩
    rcases List.mem_append.mp mem with old | new
    · exact .inl ⟨p, old, h⟩
    · rw [List.mem_singleton] at new
      subst new
      exact .inr h
  · rintro (⟨p, mem, h⟩ | h)
    · exact ⟨p, List.mem_append_left _ mem, h⟩
    · exact ⟨(i, j), List.mem_append_right _ (List.mem_singleton_self _), h⟩

private theorem frozen_step {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) {level : Nat}
    {C : Skeleton n} (symm : Symmetric C) {done : List (Fin n × Fin n)} {t : State n}
    (inv : ∀ x y, t.skeleton x y = true ↔ C x y = true ∧ ¬ Hit table C level done x y)
    (i j : Fin n) :
    ∀ x y, (testPair table (σ.candidates level C i j) t i j).skeleton x y = true ↔
      C x y = true ∧ ¬ Hit table C level (done ++ [(i, j)]) x y := by
  have tsymm : ∀ x y, t.skeleton x y = t.skeleton y x := by
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [inv, inv, symm x y]
    constructor <;> rintro ⟨c, nohit⟩ <;> refine ⟨c, fun ⟨p, mem, h⟩ => nohit ⟨p, mem, h.symm⟩⟩
  intro x y
  rw [hit_append_iff]
  rcases testPair_cases table (σ.candidates level C i j) t i j with
    ⟨absent, eq⟩ | ⟨present, none, eq⟩ | ⟨present, S, inside, separating, eq⟩
  · rw [eq, inv]
    constructor
    · rintro ⟨c, nohit⟩
      refine ⟨c, ?_⟩
      rintro (old | (⟨same, _⟩ | ⟨same, _⟩))
      · exact nohit old
      · cases same
        have := (inv _ _).mpr ⟨c, nohit⟩
        rw [absent] at this
        cases this
      · cases same
        have := (inv _ _).mpr ⟨c, nohit⟩
        rw [tsymm, absent] at this
        cases this
    · rintro ⟨c, nohit⟩
      exact ⟨c, fun old => nohit (.inl old)⟩
  · have notSep : ¬ Separable table C level i j := by
      rintro ⟨S, candidate, separating⟩
      rw [none S ((valid.exact level C i j S).mpr candidate)] at separating
      cases separating
    rw [eq, inv]
    constructor
    · rintro ⟨c, nohit⟩
      refine ⟨c, ?_⟩
      rintro (old | (⟨same, sep⟩ | ⟨same, sep⟩))
      · exact nohit old
      · cases same
        exact notSep sep
      · cases same
        exact notSep sep
    · rintro ⟨c, nohit⟩
      exact ⟨c, fun old => nohit (.inl old)⟩
  · have sep : Separable table C level i j :=
      ⟨S, (valid.exact level C i j S).mp inside, separating⟩
    rw [eq, removeEdge_skeleton]
    by_cases pair : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
    · rw [ite_eq_left pair]
      constructor
      · intro h
        cases h
      · rintro ⟨_, nohit⟩
        refine (nohit ?_).elim
        rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨rfl, sep⟩)
        · exact .inr (.inr ⟨rfl, sep⟩)
    · rw [ite_eq_right pair, inv]
      constructor
      · rintro ⟨c, nohit⟩
        refine ⟨c, ?_⟩
        rintro (old | (⟨same, _⟩ | ⟨same, _⟩))
        · exact nohit old
        · cases same
          exact pair (.inl ⟨rfl, rfl⟩)
        · cases same
          exact pair (.inr ⟨rfl, rfl⟩)
      · rintro ⟨c, nohit⟩
        exact ⟨c, fun old => nohit (.inl old)⟩

private theorem frozen_sweep {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) {level : Nat}
    {C : Skeleton n} (symm : Symmetric C) :
    ∀ (ps done : List (Fin n × Fin n)) (t : State n),
      (∀ x y, t.skeleton x y = true ↔ C x y = true ∧ ¬ Hit table C level done x y) →
      ∀ x y, (sweep table (fun _ i j => σ.candidates level C i j) ps t).skeleton x y = true ↔
        C x y = true ∧ ¬ Hit table C level (done ++ ps) x y
  | [], done, t, inv => by
    intro x y
    rw [List.append_nil]
    exact inv x y
  | p :: rest, done, t, inv => by
    have next := frozen_step valid symm inv p.1 p.2
    have eq : done ++ p :: rest = (done ++ [(p.1, p.2)]) ++ rest := by simp
    rw [eq]
    exact frozen_sweep valid symm rest _ _ next

/-- One level of PC-stable computes `nextSkeleton`, for every valid schedule. -/
theorem stableLevel_skeleton {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    (level : Nat) {s : State n} (symm : Symmetric s.skeleton) :
    (stableLevel table σ level s).skeleton = nextSkeleton table level s.skeleton := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  have start : ∀ x y, s.skeleton x y = true ↔
      s.skeleton x y = true ∧ ¬ Hit table s.skeleton level [] x y := by
    intro x y
    exact ⟨fun h => ⟨h, fun ⟨_, mem, _⟩ => by cases mem⟩, And.left⟩
  rw [stableLevel, frozen_sweep valid symm _ [] s start, List.nil_append, nextSkeleton_true_iff]
  constructor
  · rintro ⟨c, nohit⟩
    refine ⟨c, fun sep => nohit ⟨(x, y), valid.covers level _ x y c, .inl ⟨rfl, sep⟩⟩,
      fun sep => nohit ⟨(y, x), valid.covers level _ y x (by rw [symm]; exact c), .inr ⟨rfl, sep⟩⟩⟩
  · rintro ⟨c, notXY, notYX⟩
    refine ⟨c, ?_⟩
    rintro ⟨_, _, ⟨_, sep⟩ | ⟨_, sep⟩⟩
    · exact notXY sep
    · exact notYX sep

/-- Colombo–Maathuis Theorem 3: after every number of levels, the skeleton of
PC-stable is the order-free `stableSkeleton`. No property of the table is used. -/
theorem stableRun_skeleton {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) :
    ∀ levels, (stableRun table σ levels).skeleton = stableSkeleton table levels
  | 0 => rfl
  | levels + 1 => by
    have ih := stableRun_skeleton (table := table) valid levels
    have symm : Symmetric (stableRun table σ levels).skeleton := by
      rw [ih]
      exact stableSkeleton_symmetric table levels
    rw [stableRun, stableLevel_skeleton valid levels symm, ih]
    rfl

theorem stableRun_skeleton_order_independent {table : Oracle n} {σ τ : Schedule n}
    (validσ : σ.Valid) (validτ : τ.Valid) (levels : Nat) :
    (stableRun table σ levels).skeleton = (stableRun table τ levels).skeleton := by
  rw [stableRun_skeleton validσ, stableRun_skeleton validτ]

/-! ## Stored separating sets -/

/-- `S` was found at `level` for the pair `{x, y}`, in one of the two orders,
among the candidates of the graph `C`. -/
def RecordedAt (table : Oracle n) (C : Skeleton n) (level : Nat) (x y : Fin n)
    (S : VertexSet n) : Prop :=
  (Candidate C level x y S ∧ table x y S = true) ∨ (Candidate C level y x S ∧ table y x S = true)

/-- The pair status during one frozen level: still present, absent before the
level, or removed during the level with a recorded separating set. -/
private def LevelInv (table : Oracle n) (level : Nat) (s t : State n) : Prop :=
  Symmetric t.skeleton ∧ (∀ x y, t.skeleton x y = true → s.skeleton x y = true) ∧
    ∀ x y, (t.skeleton x y = true ∧ t.sepset x y = s.sepset x y) ∨
      (s.skeleton x y = false ∧ t.sepset x y = s.sepset x y) ∨
      (s.skeleton x y = true ∧ t.skeleton x y = false ∧
        ∃ S, t.sepset x y = some S ∧ RecordedAt table s.skeleton level x y S)

private theorem levelInv_step {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) {level : Nat}
    {s t : State n} (inv : LevelInv table level s t) (i j : Fin n) :
    LevelInv table level s (testPair table (σ.candidates level s.skeleton i j) t i j) := by
  obtain ⟨symm, le, status⟩ := inv
  rcases testPair_cases table (σ.candidates level s.skeleton i j) t i j with
    ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨present, S, inside, separating, eq⟩
  · rw [eq]
    exact ⟨symm, le, status⟩
  · rw [eq]
    exact ⟨symm, le, status⟩
  · rw [eq]
    have candidate := (valid.exact level s.skeleton i j S).mp inside
    refine ⟨removeEdge_symmetric symm i j S, fun x y h => le x y (testPair_skeleton_le
      (by rw [eq]; exact h)), fun x y => ?_⟩
    by_cases pair : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
    · refine .inr (.inr ⟨?_, by rw [removeEdge_skeleton, ite_eq_left pair], S,
        by rw [removeEdge_sepset, ite_eq_left pair], ?_⟩)
      · rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact le _ _ present
        · exact le _ _ (by rw [symm]; exact present)
      · rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨candidate, separating⟩
        · exact .inr ⟨candidate, separating⟩
    · have sk : (removeEdge t i j S).skeleton x y = t.skeleton x y := by
        rw [removeEdge_skeleton, ite_eq_right pair]
      have sp : (removeEdge t i j S).sepset x y = t.sepset x y := by
        rw [removeEdge_sepset, ite_eq_right pair]
      rw [sk, sp]
      exact status x y

private theorem stableLevel_inv {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    (level : Nat) {s : State n} (symm : Symmetric s.skeleton) :
    LevelInv table level s (stableLevel table σ level s) := by
  apply sweep_induction (LevelInv table level s) (fun t p _ inv => levelInv_step valid inv p.1 p.2)
  refine ⟨symm, fun _ _ h => h, fun x y => ?_⟩
  cases h : s.skeleton x y with
  | true => exact .inl ⟨rfl, rfl⟩
  | false => exact .inr (.inl ⟨rfl, rfl⟩)

/-- The stored separating sets of PC-stable: a pair has one exactly when it
was removed, and it was recorded at the order-free level of the removal. -/
theorem stableRun_sepset {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) :
    ∀ levels, (∀ x y, (stableRun table σ levels).sepset x y = none ↔
        (x = y ∨ stableSkeleton table levels x y = true)) ∧
      ∀ x y S, (stableRun table σ levels).sepset x y = some S →
        ∃ level < levels, stableSkeleton table level x y = true ∧
          stableSkeleton table (level + 1) x y = false ∧
          RecordedAt table (stableSkeleton table level) level x y S
  | 0 => by
    refine ⟨fun x y => ⟨fun _ => ?_, fun _ => rfl⟩, fun x y S h => by
      simp [stableRun, initial] at h⟩
    by_cases h : x = y
    · exact .inl h
    · exact .inr (by simp [stableSkeleton, complete, h])
  | levels + 1 => by
    obtain ⟨noneIff, recorded⟩ := stableRun_sepset (table := table) valid levels
    have skel := stableRun_skeleton (table := table) valid levels
    have symm : Symmetric (stableRun table σ levels).skeleton := by
      rw [skel]
      exact stableSkeleton_symmetric table levels
    obtain ⟨_, _, status⟩ := stableLevel_inv (table := table) valid levels symm
    have next : (stableRun table σ (levels + 1)).skeleton = stableSkeleton table (levels + 1) :=
      stableRun_skeleton valid (levels + 1)
    change (stableLevel table σ levels (stableRun table σ levels)).skeleton = _ at next
    refine ⟨fun x y => ?_, fun x y S h => ?_⟩
    · change (stableLevel table σ levels (stableRun table σ levels)).sepset x y = none ↔ _
      rw [← next]
      rcases status x y with ⟨present, same⟩ | ⟨absent, same⟩ | ⟨wasThere, gone, S, eq, _⟩
      · have before : (stableRun table σ levels).skeleton x y = true := sweep_skeleton_le present
        rw [skel] at before
        rw [same, noneIff]
        simp [before, present]
      · have gone : (stableLevel table σ levels (stableRun table σ levels)).skeleton x y = false :=
          Bool.eq_false_iff.mpr fun h => by rw [sweep_skeleton_le h] at absent; cases absent
        rw [skel] at absent
        rw [same, noneIff, absent, gone]
      · rw [eq, gone]
        have distinct : x ≠ y := by
          rw [skel] at wasThere
          exact stableSkeleton_ne wasThere
        simp [distinct]
    · change (stableLevel table σ levels (stableRun table σ levels)).sepset x y = some S at h
      rcases status x y with ⟨_, same⟩ | ⟨_, same⟩ | ⟨wasThere, gone, T, eq, rec⟩
      · obtain ⟨level, lt, r⟩ := recorded x y S (by rw [← same]; exact h)
        exact ⟨level, by omega, r⟩
      · obtain ⟨level, lt, r⟩ := recorded x y S (by rw [← same]; exact h)
        exact ⟨level, by omega, r⟩
      · rw [eq] at h
        cases h
        rw [skel] at wasThere rec
        refine ⟨levels, Nat.lt_succ_self _, wasThere, ?_, rec⟩
        rw [← next]
        exact gone

/-- The level at which a pair is removed is unique. -/
theorem removal_level_unique {table : Oracle n} {x y : Fin n} {a b : Nat}
    (presentA : stableSkeleton table a x y = true)
    (goneA : stableSkeleton table (a + 1) x y = false)
    (presentB : stableSkeleton table b x y = true)
    (goneB : stableSkeleton table (b + 1) x y = false) :
    a = b := by
  apply Classical.byContradiction
  intro different
  rcases Nat.lt_or_gt_of_ne different with lt | gt
  · have := stableSkeleton_antitone table (show a + 1 ≤ b by omega) presentB
    rw [goneA] at this
    cases this
  · have := stableSkeleton_antitone table (show b + 1 ≤ a by omega) presentA
    rw [goneB] at this
    cases this

/-- Whether a pair has a stored separating set, and the size of that set,
do not depend on the schedule. -/
theorem stableRun_sepset_card_order_independent {table : Oracle n} {σ τ : Schedule n}
    (validσ : σ.Valid) (validτ : τ.Valid) (levels : Nat) {x y : Fin n} {S T : VertexSet n}
    (hS : (stableRun table σ levels).sepset x y = some S)
    (hT : (stableRun table τ levels).sepset x y = some T) : card S = card T := by
  obtain ⟨a, _, presentA, goneA, recA⟩ := (stableRun_sepset validσ levels).2 x y S hS
  obtain ⟨b, _, presentB, goneB, recB⟩ := (stableRun_sepset validτ levels).2 x y T hT
  have same := removal_level_unique presentA goneA presentB goneB
  have cardS : card S = a := by rcases recA with ⟨c, _⟩ | ⟨c, _⟩ <;> exact c.2
  have cardT : card T = b := by rcases recB with ⟨c, _⟩ | ⟨c, _⟩ <;> exact c.2
  omega

theorem stableRun_sepset_none_order_independent {table : Oracle n} {σ τ : Schedule n}
    (validσ : σ.Valid) (validτ : τ.Valid) (levels : Nat) (x y : Fin n) :
    (stableRun table σ levels).sepset x y = none ↔
      (stableRun table τ levels).sepset x y = none := by
  rw [(stableRun_sepset validσ levels).1, (stableRun_sepset validτ levels).1]

/-- A stored separating set avoids both endpoints and is declared independent
by the table in one of the two orders. -/
theorem stableRun_sepset_separates {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    {levels : Nat} {x y : Fin n} {S : VertexSet n}
    (h : (stableRun table σ levels).sepset x y = some S) :
    S x = false ∧ S y = false ∧ (table x y S = true ∨ table y x S = true) := by
  obtain ⟨_, _, _, _, rec⟩ := (stableRun_sepset valid levels).2 x y S h
  rcases rec with ⟨⟨sub, _⟩, sep⟩ | ⟨⟨sub, _⟩, sep⟩
  · refine ⟨Bool.eq_false_iff.mpr fun hx => (sub x hx).2.1 rfl,
      Bool.eq_false_iff.mpr fun hy => (sub y hy).2.2 rfl, .inl sep⟩
  · refine ⟨Bool.eq_false_iff.mpr fun hx => (sub x hx).2.2 rfl,
      Bool.eq_false_iff.mpr fun hy => (sub y hy).2.1 rfl, .inr sep⟩

/-- A pair declared independent given the empty set is removed at level `0`
and stores the empty set, for every valid schedule. -/
theorem stableRun_sepset_of_marginal {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    {x y : Fin n} (distinct : x ≠ y) (marginal : table x y (fun _ => false) = true)
    {levels : Nat} (started : 1 ≤ levels) :
    (stableRun table σ levels).sepset x y = some (fun _ => false) := by
  have gone : stableSkeleton table 1 x y = false := by
    apply Bool.eq_false_iff.mpr
    intro present
    exact (nextSkeleton_true_iff.mp present).2.1 ⟨_, candidate_empty _ x y, marginal⟩
  have absent : stableSkeleton table levels x y = false :=
    Bool.eq_false_iff.mpr fun present => by
      rw [stableSkeleton_antitone table started present] at gone
      cases gone
  cases stored : (stableRun table σ levels).sepset x y with
  | none =>
    rcases ((stableRun_sepset valid levels).1 x y).mp stored with same | present
    · exact (distinct same).elim
    · rw [absent] at present
      cases present
  | some S =>
    obtain ⟨level, _, present, _, recorded⟩ := (stableRun_sepset valid levels).2 x y S stored
    have zero : level = 0 := by
      apply Classical.byContradiction
      intro positive
      rw [stableSkeleton_antitone table (show 1 ≤ level by omega) present] at gone
      cases gone
    have size : card S = 0 := by
      rcases recorded with ⟨candidate, _⟩ | ⟨candidate, _⟩ <;> rw [candidate.2, zero]
    exact congrArg some (funext fun v => card_eq_zero_iff.mp size v)

/-! ## The original adjacency step -/

theorem liveRun_le {table : Oracle n} {σ : Schedule n} {levels : Nat} {x y : Fin n}
    (present : (liveRun table σ (levels + 1)).skeleton x y = true) :
    (liveRun table σ levels).skeleton x y = true :=
  sweep_skeleton_le present

theorem liveRun_antitone {table : Oracle n} {σ : Schedule n} {early late : Nat}
    (before : early ≤ late) {x y : Fin n} (present : (liveRun table σ late).skeleton x y = true) :
    (liveRun table σ early).skeleton x y = true := by
  induction late with
  | zero => rwa [Nat.eq_zero_of_le_zero before]
  | succ late ih =>
    by_cases same : early = late + 1
    · rwa [same]
    · exact ih (by omega) (liveRun_le present)

theorem liveRun_ne {table : Oracle n} {σ : Schedule n} {levels : Nat} {x y : Fin n}
    (present : (liveRun table σ levels).skeleton x y = true) : x ≠ y := by
  have start := liveRun_antitone (Nat.zero_le levels) present
  simpa [liveRun, initial, complete] using start

theorem liveRun_symmetric (table : Oracle n) (σ : Schedule n) :
    ∀ levels, Symmetric (liveRun table σ levels).skeleton
  | 0 => fun x y => by simp only [liveRun, initial, complete]; exact bne_comm
  | levels + 1 =>
    sweep_induction (fun t => Symmetric t.skeleton)
      (fun _ p _ symm => testPair_symmetric symm p.1 p.2) (liveRun_symmetric table σ levels)

/-- Status of each pair during one level whose candidate sets have size
`level` and avoid the tested pair. -/
private def LiveInv (table : Oracle n) (level : Nat) (s t : State n) : Prop :=
  Symmetric t.skeleton ∧ (∀ x y, t.skeleton x y = true → s.skeleton x y = true) ∧
    ∀ x y, (t.sepset x y = s.sepset x y ∧ (t.skeleton x y = true ∨ s.skeleton x y = false)) ∨
      (s.skeleton x y = true ∧ t.skeleton x y = false ∧ ∃ S, t.sepset x y = some S ∧
        card S = level ∧ S x = false ∧ S y = false ∧ (table x y S = true ∨ table y x S = true))

private theorem liveInv_step {table : Oracle n} {level : Nat} {cands : List (VertexSet n)}
    {s t : State n} (inv : LiveInv table level s t) (i j : Fin n)
    (sized : ∀ S ∈ cands, card S = level ∧ S i = false ∧ S j = false) :
    LiveInv table level s (testPair table cands t i j) := by
  obtain ⟨symm, le, status⟩ := inv
  rcases testPair_cases table cands t i j with
    ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨present, S, inside, separating, eq⟩
  · rw [eq]
    exact ⟨symm, le, status⟩
  · rw [eq]
    exact ⟨symm, le, status⟩
  · rw [eq]
    obtain ⟨size, iOut, jOut⟩ := sized S inside
    refine ⟨removeEdge_symmetric symm i j S, fun x y h => le x y (testPair_skeleton_le
      (by rw [eq]; exact h)), fun x y => ?_⟩
    by_cases pair : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
    · refine .inr ⟨?_, by rw [removeEdge_skeleton, ite_eq_left pair], S,
        by rw [removeEdge_sepset, ite_eq_left pair], size, ?_⟩
      · rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact le _ _ present
        · exact le _ _ (by rw [symm]; exact present)
      · rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨iOut, jOut, .inl separating⟩
        · exact ⟨jOut, iOut, .inr separating⟩
    · have sk : (removeEdge t i j S).skeleton x y = t.skeleton x y := by
        rw [removeEdge_skeleton, ite_eq_right pair]
      have sp : (removeEdge t i j S).sepset x y = t.sepset x y := by
        rw [removeEdge_sepset, ite_eq_right pair]
      rw [sk, sp]
      exact status x y

private theorem liveLevel_inv {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    (level : Nat) {s : State n} (symm : Symmetric s.skeleton) :
    LiveInv table level s (liveLevel table σ level s) := by
  apply sweep_induction (LiveInv table level s) (fun t p _ inv => liveInv_step inv p.1 p.2
    (fun S inside => by
      have candidate := (valid.exact level t.skeleton p.1 p.2 S).mp inside
      exact ⟨candidate.2, candidate.left_out, candidate.right_out⟩))
  refine ⟨symm, fun _ _ h => h, fun x y => .inl ⟨rfl, ?_⟩⟩
  cases h : s.skeleton x y with
  | true => exact .inl rfl
  | false => exact .inr rfl

/-- The stored separating sets of the original adjacency step: every removed
pair has one, of the size of the level of its removal, avoiding the pair and
declared independent by the table in one of the two orders. -/
theorem liveRun_sepset {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) :
    ∀ levels, (∀ x y, x ≠ y → (liveRun table σ levels).skeleton x y = false →
        (liveRun table σ levels).sepset x y ≠ none) ∧
      ∀ x y S, (liveRun table σ levels).sepset x y = some S →
        ∃ level < levels, (liveRun table σ level).skeleton x y = true ∧
          (liveRun table σ (level + 1)).skeleton x y = false ∧ card S = level ∧
          S x = false ∧ S y = false ∧ (table x y S = true ∨ table y x S = true)
  | 0 => by
    refine ⟨fun x y distinct absent => ?_, fun x y S h => by simp [liveRun, initial] at h⟩
    simp [liveRun, initial, complete, distinct] at absent
  | levels + 1 => by
    obtain ⟨stored, recorded⟩ := liveRun_sepset (table := table) valid levels
    obtain ⟨_, _, status⟩ := liveLevel_inv (table := table) valid levels
      (liveRun_symmetric table σ levels)
    refine ⟨fun x y distinct absent => ?_, fun x y S h => ?_⟩
    · change (liveLevel table σ levels (liveRun table σ levels)).skeleton x y = false at absent
      change (liveLevel table σ levels (liveRun table σ levels)).sepset x y ≠ none
      rcases status x y with ⟨same, there | before⟩ | ⟨_, _, S, eq, _⟩
      · rw [absent] at there
        cases there
      · rw [same]
        exact stored x y distinct before
      · rw [eq]
        exact Option.some_ne_none S
    · change (liveLevel table σ levels (liveRun table σ levels)).sepset x y = some S at h
      rcases status x y with ⟨same, _⟩ | ⟨wasThere, gone, T, eq, size, xOut, yOut, sep⟩
      · obtain ⟨level, lt, r⟩ := recorded x y S (by rw [← same]; exact h)
        exact ⟨level, by omega, r⟩
      · rw [eq] at h
        cases h
        exact ⟨levels, Nat.lt_succ_self _, wasThere, gone, size, xOut, yOut, sep⟩

/-- In the original adjacency step as well, a pair declared independent given
the empty set is removed at level `0` and stores the empty set. -/
theorem liveRun_sepset_of_marginal {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    {x y : Fin n} (distinct : x ≠ y) (marginal : table x y (fun _ => false) = true)
    {levels : Nat} (started : 1 ≤ levels) :
    (liveRun table σ levels).sepset x y = some (fun _ => false) := by
  have gone : (liveRun table σ 1).skeleton x y = false := by
    apply sweep_removes (fun _ => True) (fun _ _ _ _ => trivial)
      (valid.covers 0 _ x y (by simp [liveRun, initial, complete, distinct]))
      (fun t _ _ => ⟨_, (valid.exact 0 t.skeleton x y _).mpr (candidate_empty _ x y), marginal⟩)
      trivial
  have absent : (liveRun table σ levels).skeleton x y = false :=
    Bool.eq_false_iff.mpr fun present => by
      rw [liveRun_antitone started present] at gone
      cases gone
  cases stored : (liveRun table σ levels).sepset x y with
  | none => exact ((liveRun_sepset valid levels).1 x y distinct absent stored).elim
  | some S =>
    obtain ⟨level, _, present, _, size, _⟩ := (liveRun_sepset valid levels).2 x y S stored
    have zero : level = 0 := by
      apply Classical.byContradiction
      intro positive
      rw [liveRun_antitone (show 1 ≤ level by omega) present] at gone
      cases gone
    rw [zero] at size
    exact congrArg some (funext fun v => card_eq_zero_iff.mp size v)

/-! ## Stopping -/

/-- A level without any candidate for a present pair changes nothing. -/
theorem sweep_eq_of_no_candidates {table : Oracle n}
    {cands : State n → Fin n → Fin n → List (VertexSet n)} {ps : List (Fin n × Fin n)}
    {s : State n} (empty : ∀ i j S, s.skeleton i j = true → S ∉ cands s i j) :
    sweep table cands ps s = s := by
  apply sweep_induction (fun t => t = s) (s := s) _ rfl
  intro t p _ ht
  rw [ht]
  show testPair table (cands s p.1 p.2) s p.1 p.2 = s
  rcases testPair_cases table (cands s p.1 p.2) s p.1 p.2 with
    ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨present, S, inside, _, _⟩
  · exact eq
  · exact eq
  · exact (empty p.1 p.2 S present inside).elim

/-- Adjacencies of `i` other than `i` and `j`, the quantity of line 18. -/
def adjCount (C : Skeleton n) (i j : Fin n) : Nat := card fun v => C i v && v != i && v != j

theorem card_le_adjCount {C : Skeleton n} {level : Nat} {i j : Fin n} {S : VertexSet n}
    (candidate : Candidate C level i j S) : card S ≤ adjCount C i j :=
  card_le_card fun v hv => by
    obtain ⟨edge, ne_i, ne_j⟩ := candidate.1 v hv
    simp [edge, ne_i, ne_j]

theorem adjCount_add_two_le {C : Skeleton n} {i j : Fin n} (distinct : i ≠ j) :
    adjCount C i j + 2 ≤ n :=
  card_add_two_le distinct (by simp) (by simp)

theorem adjCount_mono {C D : Skeleton n} (sub : ∀ x y, C x y = true → D x y = true) (i j : Fin n) :
    adjCount C i j ≤ adjCount D i j :=
  card_le_card fun v hv => by
    simp only [Bool.and_eq_true] at hv ⊢
    exact ⟨⟨sub _ _ hv.1.1, hv.1.2⟩, hv.2⟩

/-- A frozen level whose present pairs all have fewer than `level` other
adjacencies changes nothing. -/
theorem stableLevel_eq_self {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) {level : Nat}
    {s : State n} (small : ∀ i j, s.skeleton i j = true → adjCount s.skeleton i j < level) :
    stableLevel table σ level s = s := by
  apply sweep_eq_of_no_candidates
  intro i j S present inside
  have candidate := (valid.exact level s.skeleton i j S).mp inside
  have := card_le_adjCount candidate
  have := small i j present
  have := candidate.2
  omega

theorem stableRun_ne {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) {levels : Nat}
    {i j : Fin n} (present : (stableRun table σ levels).skeleton i j = true) : i ≠ j := by
  rw [stableRun_skeleton valid] at present
  exact stableSkeleton_ne present

/-- Levels from `n - 1` on change nothing. -/
theorem stableRun_stationary {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) {levels : Nat}
    (enough : n - 1 ≤ levels) :
    ∀ extra, stableRun table σ (levels + extra) = stableRun table σ levels
  | 0 => rfl
  | extra + 1 => by
    have ih := stableRun_stationary (table := table) valid enough extra
    change stableLevel table σ (levels + extra) (stableRun table σ (levels + extra)) = _
    rw [ih]
    apply stableLevel_eq_self valid
    intro i j present
    have := adjCount_add_two_le (C := (stableRun table σ levels).skeleton)
      (stableRun_ne valid present)
    omega

/-- The stopping rule of Algorithm 4.1, line 18, after level `level`: every
remaining pair has at most `level` other adjacencies in the graph frozen at
the start of that level. The graphs involved are order-free. -/
def StopsAfter (table : Oracle n) (level : Nat) : Prop :=
  ∀ i j, stableSkeleton table (level + 1) i j = true →
    adjCount (stableSkeleton table level) i j ≤ level

/-- Once the stopping rule holds, later levels change nothing. -/
theorem stableRun_eq_of_stopsAfter {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    {level : Nat} (stops : StopsAfter table level) :
    ∀ extra, stableRun table σ (level + 1 + extra) = stableRun table σ (level + 1)
  | 0 => rfl
  | extra + 1 => by
    have ih := stableRun_eq_of_stopsAfter (σ := σ) valid stops extra
    change stableLevel table σ (level + 1 + extra) (stableRun table σ (level + 1 + extra)) = _
    rw [ih]
    apply stableLevel_eq_self valid
    intro i j present
    rw [stableRun_skeleton valid] at present ⊢
    have shrink := adjCount_mono (fun x y h => nextSkeleton_le h) i j
      (C := stableSkeleton table (level + 1)) (D := stableSkeleton table level)
    have := stops i j present
    omega

/-- The stopping rule holds at the latest after level `n - 2`. -/
theorem stopsAfter_of_le {table : Oracle n} {level : Nat} (enough : n ≤ level + 2) :
    StopsAfter table level := by
  intro i j present
  have := adjCount_add_two_le (C := stableSkeleton table level) (stableSkeleton_ne present)
  omega

/-- Levels from `n - 1` on change nothing in the original adjacency step either. -/
theorem liveRun_stationary {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) {levels : Nat}
    (enough : n - 1 ≤ levels) : ∀ extra, liveRun table σ (levels + extra) = liveRun table σ levels
  | 0 => rfl
  | extra + 1 => by
    have ih := liveRun_stationary (table := table) valid enough extra
    change liveLevel table σ (levels + extra) (liveRun table σ (levels + extra)) = _
    rw [ih]
    apply sweep_eq_of_no_candidates
    intro i j S present inside
    have candidate := (valid.exact (levels + extra) _ i j S).mp inside
    have := card_add_two_le (liveRun_ne present) candidate.left_out candidate.right_out
    have := candidate.2
    omega

/-- With the stopping rule, PC-stable returns the state after `level + 1`
levels; it equals the state after `n - 1` or more levels. -/
theorem stableRun_stopped_eq {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    {level : Nat} (stops : StopsAfter table level) :
    stableRun table σ (level + 1) = stableRun table σ (max (level + 1) (n - 1)) := by
  have := stableRun_eq_of_stopsAfter valid stops (max (level + 1) (n - 1) - (level + 1))
  rw [Nat.add_sub_of_le (Nat.le_max_left _ _)] at this
  exact this.symm

/-- The stopping rule of the original adjacency step (Algorithm 3.2, line 15;
step S2 of Ramsey et al. 2006), checked before level `level`: every remaining
pair has fewer than `level` other adjacencies in the current graph. -/
def LiveStopsAt (table : Oracle n) (σ : Schedule n) (level : Nat) : Prop :=
  ∀ i j, (liveRun table σ level).skeleton i j = true →
    adjCount (liveRun table σ level).skeleton i j < level

/-- Once the stopping rule holds, later levels change nothing. -/
theorem liveRun_eq_of_stopsAt {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    {level : Nat} (stops : LiveStopsAt table σ level) :
    ∀ extra, liveRun table σ (level + extra) = liveRun table σ level
  | 0 => rfl
  | extra + 1 => by
    have ih := liveRun_eq_of_stopsAt valid stops extra
    change liveLevel table σ (level + extra) (liveRun table σ (level + extra)) = _
    rw [ih]
    apply sweep_eq_of_no_candidates
    intro i j S present inside
    have candidate := (valid.exact (level + extra) _ i j S).mp inside
    have := card_le_adjCount candidate
    have := stops i j present
    have := candidate.2
    omega

/-- The stopping rule holds at the latest before level `n - 1`. -/
theorem liveStopsAt_of_le {table : Oracle n} {σ : Schedule n} {level : Nat}
    (enough : n - 1 ≤ level) : LiveStopsAt table σ level := by
  intro i j present
  have := adjCount_add_two_le (C := (liveRun table σ level).skeleton) (liveRun_ne present)
  omega

/-- With the stopping rule, the original adjacency step returns the state
after `level` levels; it equals the state after `n - 1` or more levels. -/
theorem liveRun_stopped_eq {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    {level : Nat} (stops : LiveStopsAt table σ level) :
    liveRun table σ level = liveRun table σ (max level (n - 1)) := by
  have := liveRun_eq_of_stopsAt valid stops (max level (n - 1) - level)
  rw [Nat.add_sub_of_le (Nat.le_max_left _ _)] at this
  exact this.symm

/-! ## Schedules induced by a variable order -/

/-- Sublists in lexicographic order with respect to the list order. -/
def sublistsLex {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: rest => (sublistsLex rest).map (a :: ·) ++ sublistsLex rest

theorem mem_sublistsLex {α : Type} {zs l : List α} : zs ∈ sublistsLex l ↔ zs.Sublist l := by
  induction l generalizing zs with
  | nil => simp [sublistsLex]
  | cons a rest ih =>
    rw [sublistsLex, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    constructor
    · rintro (⟨ws, mem, rfl⟩ | sub)
      · exact .inr ⟨ws, rfl, ih.mp mem⟩
      · exact .inl sub
    · rintro (sub | ⟨ws, rfl, sub⟩)
      · exact .inr sub
      · exact .inl ⟨ws, ih.mpr sub, rfl⟩

/-- Pairs in lexicographic order of `order`, and candidate sets as the
lexicographically ordered sublists of `order` restricted to the frozen
adjacencies, as in the pcalg and TETRAD implementations described in
Section 3.3. -/
def Schedule.ofOrder (order : List (Fin n)) : Schedule n where
  pairs _ _ := order.flatMap fun i => order.map fun j => (i, j)
  candidates level C i j :=
    ((sublistsLex (order.filter fun v => C i v && v != i && v != j)).filter
      (fun zs => zs.length == level)).map ofList

theorem Schedule.ofOrder_valid {order : List (Fin n)} (nodup : order.Nodup)
    (every : ∀ v, v ∈ order) : (Schedule.ofOrder order).Valid := by
  refine ⟨fun level C i j _ => ?_, fun level C i j S => ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, every i, List.mem_map.mpr ⟨j, every j, rfl⟩⟩
  · let base := order.filter fun v => C i v && v != i && v != j
    have baseNodup : base.Nodup := nodup.sublist List.filter_sublist
    have inBase (v : Fin n) : v ∈ base ↔ C i v = true ∧ v ≠ i ∧ v ≠ j := by
      simp [base, List.mem_filter, every v, and_assoc]
    change S ∈ ((sublistsLex base).filter (fun zs => zs.length == level)).map ofList ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨zs, mem, rfl⟩
      rw [List.mem_filter, mem_sublistsLex, beq_iff_eq] at mem
      obtain ⟨sub, length⟩ := mem
      refine ⟨fun v hv => (inBase v).mp (sub.subset ?_), ?_⟩
      · simpa [ofList, List.contains_iff_mem] using hv
      · rw [card_ofList (baseNodup.sublist sub), length]
    · rintro ⟨sub, size⟩
      refine ⟨base.filter S, ?_, ?_⟩
      · rw [List.mem_filter, mem_sublistsLex, beq_iff_eq]
        refine ⟨List.filter_sublist, ?_⟩
        rw [← size, card, List.countP_eq_length_filter]
        apply length_eq_of_nodup_of_mem_iff (baseNodup.sublist List.filter_sublist)
          ((List.nodup_finRange n).sublist List.filter_sublist)
        intro v
        simp only [List.mem_filter, List.mem_finRange, true_and]
        exact ⟨And.right, fun hv => ⟨(inBase v).mpr (sub v hv), hv⟩⟩
      · funext v
        apply Bool.eq_iff_iff.mpr
        simp only [ofList, List.contains_iff_mem, List.mem_filter]
        exact ⟨And.right, fun hv => ⟨(inBase v).mpr (sub v hv), hv⟩⟩

/-- The schedule induced by the natural order of the vertices. -/
def Schedule.canonical (n : Nat) : Schedule n := Schedule.ofOrder (List.finRange n)

theorem Schedule.canonical_valid (n : Nat) : (Schedule.canonical n).Valid :=
  Schedule.ofOrder_valid (List.nodup_finRange n) List.mem_finRange

end

end OpenCausalScience.Discovery.PCStable
