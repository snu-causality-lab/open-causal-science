module
public import OpenCausalScience.Papers.Tian2004.IntrinsicIdentify

/-! # Reachable closures and arid graphs

Shpitser, Evans and Richardson, *Acyclic Linear SEMs Obey the Nested Markov
Property*, UAI 2018, §4.1–4.2, pp. 4–5: the reachable closure of a set,
Propositions 2–4, Lemma 5 and Definition 7. A vertex remains fixable after
other vertices are fixed; the paper cites Lemma 27 of Richardson, Evans,
Robins and Shpitser (arXiv:1701.06686v2) for this step, which appears here
as `fixable_of_subset`.

A conditional graph is given by the original graph and the list `current` of
random vertices. Fixability only uses edges between current vertices, so the
arrowheads at fixed vertices need not be deleted. Sets are lists compared by
membership. `reachableClosure` fixes vertices outside the target while one is
fixable. `closure_unique` shows that every such run, and every reachable
closure in the sense of the paper, has the same members.

Source: https://www.auai.org/uai2018/proceedings/papers/255.pdf#page=4
-/

namespace OpenCausalScience.Papers.RichardsonEtAl2023.ReachableClosure

open TianPearl2003.IdentifyRecurrence TianPearl2003.IdentifyReachability
open Shpitser2023.FixedPointObstruction RichardsonEtAl2023.Fixing Tian2004.IntrinsicIdentify

@[expose] public section

variable {n : Nat}

/-! ## Walks inside the current set -/

theorem reached_trans {edge : Fin n → Fin n → Bool} {current : Vertices n}
    {seeds : Fin n → Bool} {join last : Fin n}
    (first : Reached edge current seeds join)
    (second : Reached edge current (· == join) last) :
    Reached edge current seeds last := by
  induction second with
  | seed _ selected => exact (beq_iff_eq.mp selected).symm ▸ first
  | step _ present next ih => exact .step ih present next

/-- The first edge of a walk that leaves its start. -/
theorem first_step {edge : Fin n → Fin n → Bool} {current : Vertices n} {start last : Fin n}
    (path : Reached edge current (· == start) last) :
    last = start ∨ ∃ next ∈ current, edge start next = true ∧
      Reached edge current (· == next) last := by
  induction path with
  | seed _ selected => exact .inl (beq_iff_eq.mp selected)
  | @step u v _ present arc ih =>
    rcases ih with same | ⟨next, nextIn, first, rest⟩
    · subst same
      exact .inr ⟨v, present, arc, .seed present (beq_iff_eq.mpr rfl)⟩
    · exact .inr ⟨next, nextIn, first, .step rest present arc⟩

theorem reached_congr_current {edge : Fin n → Fin n → Bool} {first second : Vertices n}
    {seeds : Fin n → Bool} (same : ∀ x, x ∈ first ↔ x ∈ second) {v : Fin n} :
    Reached edge first seeds v ↔ Reached edge second seeds v :=
  ⟨Reached.extend_current (fun x h => (same x).mp h),
   Reached.extend_current (fun x h => (same x).mpr h)⟩

theorem reached_congr_edge {first second : Fin n → Fin n → Bool} {current : Vertices n}
    {seeds : Fin n → Bool}
    (same : ∀ a b, a ∈ current → b ∈ current → (first a b = true ↔ second a b = true))
    {v : Fin n} (path : Reached first current seeds v) : Reached second current seeds v := by
  induction path with
  | seed present selected => exact .seed present selected
  | step before present arc ih =>
    exact .step ih present ((same _ _ before.in_current present).mp arc)

theorem prepend_arrow {graph : MixedGraph n} {current : Vertices n} {s c w : Fin n}
    (present : s ∈ current) (arrow : graph.edge s false c true = true)
    (rest : descendant graph current c w) : descendant graph current s w := by
  induction rest with
  | @seed a inside selected =>
    have same : a = c := beq_iff_eq.mp selected
    subst same
    exact .step (.seed present (beq_iff_eq.mpr rfl)) inside arrow
  | step _ inside next ih => exact .step ih inside next

theorem rank_le_of_descendant {graph : MixedGraph n} {current : Vertices n}
    {rank : Fin n → Nat}
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {v w : Fin n} (path : descendant graph current v w) : rank v ≤ rank w := by
  induction path with
  | seed _ selected => exact Nat.le_of_eq (congrArg rank (beq_iff_eq.mp selected).symm)
  | step _ _ arrow ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (ranked _ _ arrow))

theorem exists_rank_bound (rank : Fin n → Nat) : ∃ bound, ∀ v, rank v < bound := by
  have listBound : ∀ l : List (Fin n), ∃ bound, ∀ v ∈ l, rank v < bound := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
    | cons x xs ih =>
      obtain ⟨bound, below⟩ := ih
      refine ⟨max (rank x + 1) bound, fun v member => ?_⟩
      rcases List.mem_cons.mp member with same | rest
      · subst same
        omega
      · have := below v rest
        omega
  obtain ⟨bound, below⟩ := listBound (List.finRange n)
  exact ⟨bound, fun v => below v (List.mem_finRange v)⟩

theorem exists_max_rank (rank : Fin n → Nat) (vertices : Vertices n) (nonempty : vertices ≠ []) :
    ∃ v ∈ vertices, ∀ w ∈ vertices, rank w ≤ rank v := by
  induction vertices with
  | nil => contradiction
  | cons head rest ih =>
    by_cases empty : rest = []
    · subst empty
      exact ⟨head, List.mem_cons_self, fun w member => by
        rw [List.mem_singleton.mp member]
        exact Nat.le_refl _⟩
    obtain ⟨v, present, bound⟩ := ih empty
    by_cases below : rank head ≤ rank v
    · exact ⟨v, List.mem_cons_of_mem head present, fun w member =>
        (List.mem_cons.mp member).elim (fun same => same ▸ below) (bound w)⟩
    · exact ⟨head, List.mem_cons_self, fun w member => (List.mem_cons.mp member).elim
        (fun same => same ▸ Nat.le_refl _) (fun p => Nat.le_trans (bound w p) (by omega))⟩

/-! ## Decidable fixability -/

/-- Directed descendants of `root` along walks inside the current random set. -/
def descendants (graph : MixedGraph n) (current : Vertices n) (root : Fin n) : Vertices n :=
  let arrow u v := graph.edge u false v true
  let visited := close arrow current (current.filter (· == root)) current.length
  current.filter visited.contains

theorem mem_descendants_iff (graph : MixedGraph n) (current : Vertices n) (root v : Fin n) :
    v ∈ descendants graph current root ↔ descendant graph current root v := by
  unfold descendants descendant
  rw [List.mem_filter, List.contains_iff_mem, mem_close_iff_reached]
  exact ⟨And.right, fun h => ⟨h.in_current, h⟩⟩

/-- A Boolean test for `Fixable`. -/
def fixableB (graph : MixedGraph n) (current : Vertices n) (v : Fin n) : Bool :=
  decide (v ∈ current) && (descendants graph current v).all fun w =>
    decide (w = v ∨ w ∉ district graph current v)

theorem fixableB_iff (graph : MixedGraph n) (current : Vertices n) (v : Fin n) :
    fixableB graph current v = true ↔ Fixable graph current v := by
  unfold fixableB Fixable
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨present, all⟩
    refine ⟨present, fun w distinct directed together => ?_⟩
    have test := all w ((mem_descendants_iff graph current v w).mpr directed)
    rw [decide_eq_true_eq] at test
    exact test.elim distinct (fun outside => outside together)
  · rintro ⟨present, all⟩
    refine ⟨present, fun w member => ?_⟩
    rw [decide_eq_true_eq]
    by_cases same : w = v
    · exact .inl same
    · exact .inr (all w same ((mem_descendants_iff graph current v w).mp member))

instance (graph : MixedGraph n) (current : Vertices n) : DecidablePred (Fixable graph current) :=
  fun v => decidable_of_iff _ (fixableB_iff graph current v)

/-! ## Fixing orders -/

/-- A fixable vertex stays fixable in any smaller random set containing it. -/
theorem fixable_of_subset {graph : MixedGraph n} {current smaller : Vertices n} {v : Fin n}
    (inside : smaller ⊆ current) (fixable : Fixable graph current v) (present : v ∈ smaller) :
    Fixable graph smaller v := by
  refine ⟨present, fun w distinct directed together => fixable.2 w distinct
    (Reached.extend_current inside directed) ?_⟩
  exact (mem_district_iff graph current v w).mpr
    (Reached.extend_current inside ((mem_district_iff graph smaller v w).mp together))

theorem fixable_congr {graph : MixedGraph n} {first second : Vertices n}
    (same : ∀ x, x ∈ first ↔ x ∈ second) {v : Fin n} :
    Fixable graph first v ↔ Fixable graph second v :=
  ⟨fun h => fixable_of_subset (fun x hx => (same x).mpr hx) h ((same v).mp h.1),
   fun h => fixable_of_subset (fun x hx => (same x).mp hx) h ((same v).mpr h.1)⟩

theorem order_final_subset {graph : MixedGraph n} {target current final : Vertices n}
    (order : FixingOrder graph target current final) : final ⊆ current := by
  induction order with
  | empty => exact fun _ h => h
  | step _ _ _ ih => exact fun _ h => (List.mem_filter.mp (ih h)).1

theorem order_retarget {graph : MixedGraph n} {old new current final : Vertices n}
    (order : FixingOrder graph old current final) (inside : ∀ v, v ∈ new → v ∈ old) :
    FixingOrder graph new current final := by
  induction order with
  | empty current => exact .empty current
  | step fixable avoids _ ih => exact .step fixable (fun h => avoids (inside _ h)) ih

/-- An order may always name its own result as the retained set. -/
theorem order_to_final {graph : MixedGraph n} {target current final : Vertices n}
    (order : FixingOrder graph target current final) : FixingOrder graph final current final := by
  induction order with
  | empty current => exact .empty current
  | @step current final v fixable _ tail ih =>
    refine .step fixable (fun member => ?_) ih
    have stays := order_final_subset tail member
    simp at stays

theorem order_append {graph : MixedGraph n} {target first middle final : Vertices n}
    (prefixOrder : FixingOrder graph target first middle)
    (suffixOrder : FixingOrder graph target middle final) :
    FixingOrder graph target first final := by
  induction prefixOrder with
  | empty => exact suffixOrder
  | step fixable avoids _ ih => exact .step fixable avoids (ih suffixOrder)

/-- Fixing orders depend on the current list only through its members. -/
theorem order_congr {graph : MixedGraph n} {target first final : Vertices n}
    (order : FixingOrder graph target first final) {second : Vertices n}
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    ∃ result, FixingOrder graph target second result ∧ ∀ x, x ∈ result ↔ x ∈ final := by
  induction order generalizing second with
  | empty current => exact ⟨second, .empty second, fun x => (same x).symm⟩
  | @step current final v fixable avoids _ ih =>
    obtain ⟨result, order', members⟩ := ih (second := second.filter (· != v)) (fun x => by
      rw [List.mem_filter, List.mem_filter, same x])
    exact ⟨result, .step ((fixable_congr same).mp fixable) avoids order', members⟩

theorem setReachable_subset {graph : MixedGraph n} {current target : Vertices n}
    (reach : SetReachable graph current target) : target ⊆ current := by
  obtain ⟨final, order, members⟩ := reach
  exact fun v h => order_final_subset order ((members v).mpr h)

theorem setReachable_refl (graph : MixedGraph n) (current : Vertices n) :
    SetReachable graph current current :=
  ⟨current, .empty current, fun _ => Iff.rfl⟩

theorem setReachable_congr {graph : MixedGraph n} {current first second : Vertices n}
    (reach : SetReachable graph current first) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    SetReachable graph current second := by
  obtain ⟨final, order, members⟩ := reach
  exact ⟨final, order_retarget order (fun v h => (same v).mpr h),
    fun v => (members v).trans (same v)⟩

theorem setReachable_trans {graph : MixedGraph n} {current middle target : Vertices n}
    (first : SetReachable graph current middle) (second : SetReachable graph middle target) :
    SetReachable graph current target := by
  obtain ⟨final₁, order₁, members₁⟩ := first
  have inside := setReachable_subset second
  obtain ⟨final₂, order₂, members₂⟩ := second
  obtain ⟨final₃, order₃, members₃⟩ := order_congr order₂ (fun x => (members₁ x).symm)
  exact ⟨final₃, order_append (order_retarget order₁ (fun _ h => inside h)) order₃,
    fun v => (members₃ v).trans (members₂ v)⟩

theorem setReachable_remove {graph : MixedGraph n} {current reached : Vertices n} {r : Fin n}
    (reach : SetReachable graph current reached) (fixable : Fixable graph reached r) :
    SetReachable graph current (removeRandom reached r) :=
  setReachable_trans reach ⟨removeRandom reached r,
    .step fixable (fun h => by simp [removeRandom] at h) (.empty _), fun _ => Iff.rfl⟩

/-- A list of vertices fixed in this order, each fixable when it is fixed. -/
def FixingSequence (graph : MixedGraph n) : Vertices n → List (Fin n) → Prop
  | _, [] => True
  | current, r :: rest =>
    Fixable graph current r ∧ FixingSequence graph (removeRandom current r) rest

theorem fixingSequence_order {graph : MixedGraph n} {target : Vertices n} :
    ∀ {current : Vertices n} {sequence : List (Fin n)}, FixingSequence graph current sequence →
      (∀ v ∈ sequence, v ∉ target) →
      FixingOrder graph target current (sequence.foldl removeRandom current)
  | current, [], _, _ => .empty current
  | _, r :: _, ⟨fixable, tail⟩, avoids =>
    .step fixable (avoids r List.mem_cons_self)
      (fixingSequence_order tail (fun v h => avoids v (List.mem_cons_of_mem r h)))

theorem exists_fixingSequence {graph : MixedGraph n} {target current final : Vertices n}
    (order : FixingOrder graph target current final) :
    ∃ sequence, FixingSequence graph current sequence ∧ (∀ v ∈ sequence, v ∉ target) ∧
      sequence.foldl removeRandom current = final := by
  induction order with
  | empty current => exact ⟨[], trivial, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | @step current final v fixable avoids _ ih =>
    obtain ⟨sequence, valid, outside, result⟩ := ih
    refine ⟨v :: sequence, ⟨fixable, valid⟩, fun w member => ?_, result⟩
    rcases List.mem_cons.mp member with same | rest
    · exact same ▸ avoids
    · exact outside w rest

/-! ## Greedy fixing -/

/-- A currently fixable vertex outside the kept vertices, if there is one. -/
def fixableOutside (graph : MixedGraph n) (keep : Fin n → Bool) (current : Vertices n) :
    Option (Fin n) :=
  current.find? fun v => !keep v && fixableB graph current v

/-- Fix vertices outside `keep` while one is fixable, for at most `fuel` steps. -/
def fixOutside (graph : MixedGraph n) (keep : Fin n → Bool) : Nat → Vertices n → Vertices n
  | 0, current => current
  | fuel + 1, current =>
    match fixableOutside graph keep current with
    | none => current
    | some r => fixOutside graph keep fuel (removeRandom current r)

/-- The reachable closure `⟨target⟩` in the conditional graph with random set `current`. -/
def reachableClosure (graph : MixedGraph n) (current target : Vertices n) : Vertices n :=
  fixOutside graph target.contains current.length current

private theorem fixableOutside_some {graph : MixedGraph n} {keep : Fin n → Bool}
    {current : Vertices n} {r : Fin n} (found : fixableOutside graph keep current = some r) :
    r ∈ current ∧ keep r = false ∧ Fixable graph current r := by
  have test := List.find?_some found
  rw [Bool.and_eq_true, Bool.not_eq_true'] at test
  exact ⟨List.mem_of_find?_eq_some found, test.1, (fixableB_iff graph current r).mp test.2⟩

private theorem fixableOutside_none {graph : MixedGraph n} {keep : Fin n → Bool}
    {current : Vertices n} (none : fixableOutside graph keep current = none) {v : Fin n}
    (fixable : Fixable graph current v) : keep v = true := by
  have test := List.find?_eq_none.mp none v fixable.1
  rw [(fixableB_iff graph current v).mpr fixable, Bool.and_true] at test
  cases kept : keep v
  · rw [kept] at test
    exact absurd rfl test
  · rfl

private theorem removeRandom_length_lt {current : Vertices n} {r : Fin n} (present : r ∈ current) :
    (removeRandom current r).length < current.length := by
  have le := List.length_filter_le (· != r) current
  apply Nat.lt_of_le_of_ne le
  intro same
  have all := List.length_filter_eq_length_iff.mp same r present
  simp at all

theorem fixOutside_order (graph : MixedGraph n) (target : Vertices n) :
    ∀ (fuel : Nat) (current : Vertices n),
      FixingOrder graph target current (fixOutside graph target.contains fuel current)
  | 0, current => .empty current
  | fuel + 1, current => by
    rw [fixOutside]
    cases found : fixableOutside graph target.contains current with
    | none => exact .empty current
    | some r =>
      obtain ⟨_, outside, fixable⟩ := fixableOutside_some found
      refine .step fixable (fun member => ?_) (fixOutside_order graph target fuel _)
      rw [List.contains_iff_mem.mpr member] at outside
      contradiction

theorem fixOutside_keeps (graph : MixedGraph n) (keep : Fin n → Bool) :
    ∀ (fuel : Nat) (current : Vertices n) (v : Fin n), v ∈ current → keep v = true →
      v ∈ fixOutside graph keep fuel current
  | 0, _, _, present, _ => present
  | fuel + 1, current, v, present, kept => by
    rw [fixOutside]
    cases found : fixableOutside graph keep current with
    | none => exact present
    | some r =>
      obtain ⟨_, outside, _⟩ := fixableOutside_some found
      refine fixOutside_keeps graph keep fuel _ v (List.mem_filter.mpr ⟨present, ?_⟩) kept
      refine bne_iff_ne.mpr (fun same => ?_)
      rw [same, outside] at kept
      contradiction

theorem fixOutside_complete (graph : MixedGraph n) (keep : Fin n → Bool) :
    ∀ (fuel : Nat) (current : Vertices n), current.length ≤ fuel →
      ∀ v, Fixable graph (fixOutside graph keep fuel current) v → keep v = true
  | 0, current, short, v, fixable => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp short)] at fixable
    exact absurd fixable.1 List.not_mem_nil
  | fuel + 1, current, short, v, fixable => by
    rw [fixOutside] at fixable
    cases found : fixableOutside graph keep current with
    | none =>
      rw [found] at fixable
      exact fixableOutside_none found fixable
    | some r =>
      rw [found] at fixable
      obtain ⟨present, _, _⟩ := fixableOutside_some found
      have shorter := removeRandom_length_lt present
      exact fixOutside_complete graph keep fuel _ (by omega) v fixable

theorem reachableClosure_order (graph : MixedGraph n) (current target : Vertices n) :
    FixingOrder graph target current (reachableClosure graph current target) :=
  fixOutside_order graph target _ current

theorem reachableClosure_subset (graph : MixedGraph n) (current target : Vertices n) :
    reachableClosure graph current target ⊆ current :=
  order_final_subset (reachableClosure_order graph current target)

theorem mem_reachableClosure_of_mem {graph : MixedGraph n} {current target : Vertices n}
    {v : Fin n} (present : v ∈ current) (member : v ∈ target) :
    v ∈ reachableClosure graph current target :=
  fixOutside_keeps graph _ _ current v present (List.contains_iff_mem.mpr member)

theorem mem_target_of_fixable {graph : MixedGraph n} {current target : Vertices n} {v : Fin n}
    (fixable : Fixable graph (reachableClosure graph current target) v) : v ∈ target :=
  List.contains_iff_mem.mp (fixOutside_complete graph _ _ current (Nat.le_refl _) v fixable)

theorem reachableClosure_congr_target (graph : MixedGraph n) (current : Vertices n)
    {first second : Vertices n} (same : ∀ v, v ∈ first ↔ v ∈ second) :
    reachableClosure graph current first = reachableClosure graph current second := by
  have contains : first.contains = second.contains := by
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, List.contains_iff_mem]
    exact same v
  unfold reachableClosure
  rw [contains]

/-- Fixability uses only the directed and bidirected edges. -/
theorem fixable_congr_graph {first second : MixedGraph n}
    (directed : ∀ a b, first.edge a false b true = second.edge a false b true)
    (bidirected : ∀ a b, first.edge a true b true = second.edge a true b true)
    (current : Vertices n) (v : Fin n) :
    Fixable first current v ↔ Fixable second current v := by
  have arrows : ∀ w, descendant first current v w ↔ descendant second current v w := fun _ =>
    ⟨reached_congr_edge fun a b _ _ => by
        show first.edge a false b true = true ↔ second.edge a false b true = true
        rw [directed],
      reached_congr_edge fun a b _ _ => by
        show second.edge a false b true = true ↔ first.edge a false b true = true
        rw [directed]⟩
  have spouses : ∀ w, w ∈ district first current v ↔ w ∈ district second current v := fun w => by
    rw [mem_district_iff, mem_district_iff]
    exact ⟨reached_congr_edge fun a b _ _ => by
        show first.edge a true b true = true ↔ second.edge a true b true = true
        rw [bidirected],
      reached_congr_edge fun a b _ _ => by
        show second.edge a true b true = true ↔ first.edge a true b true = true
        rw [bidirected]⟩
  constructor
  · rintro ⟨present, all⟩
    exact ⟨present, fun w distinct path together =>
      all w distinct ((arrows w).mpr path) ((spouses w).mpr together)⟩
  · rintro ⟨present, all⟩
    exact ⟨present, fun w distinct path together =>
      all w distinct ((arrows w).mp path) ((spouses w).mp together)⟩

theorem fixableB_congr_graph {first second : MixedGraph n}
    (directed : ∀ a b, first.edge a false b true = second.edge a false b true)
    (bidirected : ∀ a b, first.edge a true b true = second.edge a true b true) :
    fixableB first = fixableB second := by
  funext current v
  exact Bool.eq_iff_iff.mpr ((fixableB_iff first current v).trans
    ((fixable_congr_graph directed bidirected current v).trans (fixableB_iff second current v).symm))

/-- Reachable closures use only the directed and bidirected edges. -/
theorem reachableClosure_congr_graph {first second : MixedGraph n}
    (directed : ∀ a b, first.edge a false b true = second.edge a false b true)
    (bidirected : ∀ a b, first.edge a true b true = second.edge a true b true) :
    reachableClosure first = reachableClosure second := by
  have tests := fixableB_congr_graph directed bidirected
  have outside : fixableOutside first = fixableOutside second := by
    funext keep current
    simp only [fixableOutside, tests]
  have run : ∀ keep fuel current,
      fixOutside first keep fuel current = fixOutside second keep fuel current := by
    intro keep fuel
    induction fuel with
    | zero => intro current; rfl
    | succ fuel ih =>
      intro current
      rw [fixOutside, fixOutside, outside]
      cases fixableOutside second keep current with
      | none => rfl
      | some r => exact ih _
  funext current target
  exact run _ _ _

/-! ## Reachable closures -/

/-- SER (2018), §4.1: `closure` is reachable, contains `target`, and every vertex
fixable in it lies in `target`. -/
def IsReachableClosure (graph : MixedGraph n) (current target closure : Vertices n) : Prop :=
  SetReachable graph current closure ∧ (∀ v ∈ target, v ∈ closure) ∧
    ∀ v, Fixable graph closure v → v ∈ target

theorem reachableClosure_spec (graph : MixedGraph n) {current target : Vertices n}
    (inside : target ⊆ current) :
    IsReachableClosure graph current target (reachableClosure graph current target) :=
  ⟨⟨_, order_to_final (reachableClosure_order graph current target), fun _ => Iff.rfl⟩,
    fun _ member => mem_reachableClosure_of_mem (inside member) member,
    fun _ fixable => mem_target_of_fixable fixable⟩

/-- A set whose fixable vertices lie in the target survives every fixing order
that keeps the target. -/
theorem subset_of_fixables_inside {graph : MixedGraph n}
    {current final bound target C : Vertices n}
    (inside : C ⊆ current) (fixables : ∀ v, Fixable graph C v → v ∈ target)
    (contained : ∀ v ∈ target, v ∈ bound) (order : FixingOrder graph bound current final) :
    C ⊆ final := by
  induction order with
  | empty => exact inside
  | @step current final v fixable avoids _ ih =>
    apply ih
    intro x member
    refine List.mem_filter.mpr ⟨inside member, bne_iff_ne.mpr fun same => ?_⟩
    subst same
    exact avoids (contained x (fixables x (fixable_of_subset inside fixable member)))

/-- A reachable closure lies inside every reachable set containing the target. -/
theorem closure_subset_of_reachable {graph : MixedGraph n} {current target C D : Vertices n}
    (closure : IsReachableClosure graph current target C) (reach : SetReachable graph current D)
    (contained : ∀ v ∈ target, v ∈ D) : C ⊆ D := by
  obtain ⟨final, order, members⟩ := reach
  exact fun v h => (members v).mp
    (subset_of_fixables_inside (setReachable_subset closure.1) closure.2.2 contained order h)

/-- SER (2018), Proposition 3: reachable closures are unique. -/
theorem closure_unique {graph : MixedGraph n} {current target C₁ C₂ : Vertices n}
    (first : IsReachableClosure graph current target C₁)
    (second : IsReachableClosure graph current target C₂) : ∀ v, v ∈ C₁ ↔ v ∈ C₂ :=
  fun _ => ⟨fun h => closure_subset_of_reachable first second.1 second.2.1 h,
    fun h => closure_subset_of_reachable second first.1 first.2.1 h⟩

theorem isReachableClosure_self {graph : MixedGraph n} {current S : Vertices n}
    (reach : SetReachable graph current S) : IsReachableClosure graph current S S :=
  ⟨reach, fun _ h => h, fun _ fixable => fixable.1⟩

/-- A reachable set is its own reachable closure. -/
theorem mem_reachableClosure_iff_of_reachable {graph : MixedGraph n} {current S : Vertices n}
    (reach : SetReachable graph current S) :
    ∀ v, v ∈ reachableClosure graph current S ↔ v ∈ S :=
  closure_unique (reachableClosure_spec graph (setReachable_subset reach))
    (isReachableClosure_self reach)

theorem reachableClosure_subset_of_reachable {graph : MixedGraph n}
    {current target D : Vertices n} (reach : SetReachable graph current D)
    (contained : target ⊆ D) : reachableClosure graph current target ⊆ D :=
  closure_subset_of_reachable
    (reachableClosure_spec graph (fun _ h => setReachable_subset reach (contained h)))
    reach (fun _ h => contained h)

theorem setReachable_reachableClosure (graph : MixedGraph n) (current target : Vertices n) :
    SetReachable graph current (reachableClosure graph current target) :=
  ⟨_, order_to_final (reachableClosure_order graph current target), fun _ => Iff.rfl⟩

/-- SER (2018), Proposition 2: reachable sets are closed under intersection. -/
theorem setReachable_inter {graph : MixedGraph n} {current A B I : Vertices n}
    (first : SetReachable graph current A) (second : SetReachable graph current B)
    (members : ∀ v, v ∈ I ↔ v ∈ A ∧ v ∈ B) : SetReachable graph current I := by
  have reachA := first
  obtain ⟨finalA, orderA, membersA⟩ := first
  let C := fixOutside graph B.contains finalA.length finalA
  have orderC : FixingOrder graph B finalA C := fixOutside_order graph B _ finalA
  have insideC : C ⊆ finalA := order_final_subset orderC
  have fixablesC : ∀ v, Fixable graph C v → v ∈ B := fun v fixable =>
    List.contains_iff_mem.mp (fixOutside_complete graph _ _ finalA (Nat.le_refl _) v fixable)
  obtain ⟨finalB, orderB, membersB⟩ := second
  have inB : C ⊆ finalB := subset_of_fixables_inside
    (fun _ h => order_final_subset orderA (insideC h)) fixablesC (fun _ h => h) orderB
  have reachC : SetReachable graph current C :=
    setReachable_trans (setReachable_congr reachA (fun x => (membersA x).symm))
      ⟨C, order_to_final orderC, fun _ => Iff.rfl⟩
  refine setReachable_congr reachC (fun v => ⟨fun h => ?_, fun h => ?_⟩)
  · exact (members v).mpr ⟨(membersA v).mp (insideC h), (membersB v).mp (inB h)⟩
  · obtain ⟨inA, inB'⟩ := (members v).mp h
    exact fixOutside_keeps graph _ _ finalA v ((membersA v).mpr inA)
      (List.contains_iff_mem.mpr inB')

theorem isReachableClosure_of_superset {graph : MixedGraph n} {current B target C : Vertices n}
    (reach : SetReachable graph current B) (closure : IsReachableClosure graph B target C) :
    IsReachableClosure graph current target C :=
  ⟨setReachable_trans reach closure.1, closure.2.1, closure.2.2⟩

/-- SER (2018), Proposition 4: for `target ⊆ B` with `B` reachable, the closure
computed after fixing the complement of `B` is the closure in the whole graph. -/
theorem mem_reachableClosure_within {graph : MixedGraph n} {current B target : Vertices n}
    (reach : SetReachable graph current B) (inside : target ⊆ B) :
    ∀ v, v ∈ reachableClosure graph B target ↔ v ∈ reachableClosure graph current target :=
  closure_unique (isReachableClosure_of_superset reach (reachableClosure_spec graph inside))
    (reachableClosure_spec graph (fun _ h => setReachable_subset reach (inside h)))

/-! ## Structure of closures -/

/-- SER (2018), Lemma 5: a vertex of the closure outside the target has a child
in the closure. -/
theorem exists_child_in_closure {graph : MixedGraph n} {C target : Vertices n} {s : Fin n}
    (fixables : ∀ v, Fixable graph C v → v ∈ target) (member : s ∈ C) (outside : s ∉ target) :
    ∃ c ∈ C, graph.edge s false c true = true := by
  have proper : ∃ w, w ≠ s ∧ descendant graph C s w := by
    apply Classical.byContradiction
    intro none
    exact outside (fixables s ⟨member, fun w distinct directed _ => none ⟨w, distinct, directed⟩⟩)
  obtain ⟨w, distinct, directed⟩ := proper
  rcases first_step directed with same | ⟨c, cIn, arrow, _⟩
  · exact absurd same distinct
  · exact ⟨c, cIn, arrow⟩

/-- In an acyclic graph every vertex of a closure has a directed path inside the
closure to a target vertex. -/
theorem reaches_target_in_closure {graph : MixedGraph n} {C target : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (fixables : ∀ v, Fixable graph C v → v ∈ target) {s : Fin n} (member : s ∈ C) :
    ∃ t ∈ target, descendant graph C s t := by
  obtain ⟨bound, below⟩ := exists_rank_bound rank
  have climb : ∀ k, ∀ s ∈ C, bound - rank s ≤ k → ∃ t ∈ target, descendant graph C s t := by
    intro k
    induction k with
    | zero =>
      intro s _ small
      have := below s
      exact absurd small (by omega)
    | succ k ih =>
      intro s member small
      by_cases inTarget : s ∈ target
      · exact ⟨s, inTarget, .seed member (beq_iff_eq.mpr rfl)⟩
      · obtain ⟨c, cIn, arrow⟩ := exists_child_in_closure fixables member inTarget
        have up := ranked s c arrow
        have := below c
        obtain ⟨t, tIn, path⟩ := ih c cIn (by omega)
        exact ⟨t, tIn, prepend_arrow member arrow path⟩
  exact climb _ s member (Nat.le_refl _)

/-- In an acyclic graph a set whose fixable vertices lie in one of its districts
is bidirected-connected. -/
theorem districtConnected_of_fixables {graph : MixedGraph n} {C target : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (fixables : ∀ v, Fixable graph C v → v ∈ target) {root : Fin n}
    (targetIn : ∀ t ∈ target, t ∈ district graph C root) : DistrictConnected graph C := by
  have order := fixing_order_to_district (graph := graph) (current := C) root rank ranked
  generalize same : district graph C root = D at order
  cases order with
  | empty =>
    rw [← same]
    exact district_connected graph _ root
  | step fixable avoids _ => exact absurd (same ▸ targetIn _ (fixables _ fixable)) avoids

theorem mem_district_self (graph : MixedGraph n) {current : Vertices n} {v : Fin n}
    (present : v ∈ current) : v ∈ district graph current v :=
  (mem_district_iff graph current v v).mpr (.seed present (beq_iff_eq.mpr rfl))

theorem mem_district_of_connected {graph : MixedGraph n} {vertices : Vertices n}
    (connected : DistrictConnected graph vertices) {u v : Fin n} (uIn : u ∈ vertices)
    (vIn : v ∈ vertices) : v ∈ district graph vertices u :=
  connected u uIn v vIn

/-- The closure of one vertex is bidirected-connected in an acyclic graph. -/
theorem singleton_closure_districtConnected {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {v : Fin n} (present : v ∈ current) :
    DistrictConnected graph (reachableClosure graph current [v]) :=
  districtConnected_of_fixables rank ranked (fun _ fixable => mem_target_of_fixable fixable)
    (root := v) (fun t member => by
      rw [List.mem_singleton.mp member]
      exact mem_district_self graph (mem_reachableClosure_of_mem present (List.mem_singleton_self v)))

/-! ## Arid graphs -/

/-- SER (2018), Definition 7: every vertex is its own reachable closure. -/
def Arid (graph : MixedGraph n) : Prop :=
  ∀ v w : Fin n, w ∈ reachableClosure graph (List.finRange n) [v] ↔ w = v

instance (graph : MixedGraph n) : Decidable (Arid graph) := by
  unfold Arid
  infer_instance

theorem arid_congr_graph {first second : MixedGraph n}
    (directed : ∀ a b, first.edge a false b true = second.edge a false b true)
    (bidirected : ∀ a b, first.edge a true b true = second.edge a true b true) :
    Arid first ↔ Arid second := by
  unfold Arid
  rw [reachableClosure_congr_graph directed bidirected]

theorem arid_iff_singletons_reachable (graph : MixedGraph n) :
    Arid graph ↔ ∀ v, SetReachable graph (List.finRange n) [v] := by
  constructor
  · intro arid v
    refine setReachable_congr (setReachable_reachableClosure graph (List.finRange n) [v])
      (fun w => ?_)
    rw [arid v w, List.mem_singleton]
  · intro reach v w
    rw [mem_reachableClosure_iff_of_reachable (reach v), List.mem_singleton]

theorem not_arid_iff (graph : MixedGraph n) :
    ¬ Arid graph ↔ ∃ v, ∃ w ∈ reachableClosure graph (List.finRange n) [v], w ≠ v := by
  constructor
  · intro notArid
    apply Classical.byContradiction
    intro none
    apply notArid
    intro v w
    constructor
    · intro member
      apply Classical.byContradiction
      intro distinct
      exact none ⟨v, w, member, distinct⟩
    · intro same
      subst same
      exact mem_reachableClosure_of_mem (List.mem_finRange w) (List.mem_singleton_self w)
  · rintro ⟨v, w, member, distinct⟩ arid
    exact distinct ((arid v w).mp member)

end
end OpenCausalScience.Papers.RichardsonEtAl2023.ReachableClosure
