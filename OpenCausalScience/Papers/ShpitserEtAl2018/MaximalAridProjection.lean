module
public import OpenCausalScience.Papers.RichardsonEtAl2023.ReachableClosure

/-! # Maximal arid projection

Shpitser, Evans and Richardson, *Acyclic Linear SEMs Obey the Nested Markov
Property*, UAI 2018, §4.2–4.3, pp. 5–6: Propositions 9–11, Definitions 12
and 13, Propositions 14–17, Theorem 19, Corollary 20, Proposition 21 and
Lemma 22. The proceedings PDF defers the proofs of Propositions 14 and 17,
Lemma 18, Theorem 19, Corollary 20, Proposition 21 and Lemma 22 to an appendix
that it does not contain; the proofs here are written from the definitions.
Theorem 19 is proved without Lemma 18, which is not formalized.

A conditional graph is the original graph with the list `current` of random
vertices. In `maximalAridProjection graph current`, `a → b` exists when `b` is
random and `a` has a child in the reachable closure `⟨b⟩`; the parent may be
fixed. `a ↔ b` exists between random vertices when neither directed
condition holds and `⟨{a, b}⟩` is bidirected-connected. No arrowhead points
at a fixed vertex. The closures are those of `ReachableClosure`. Acyclicity is
a rank that increases along directed edges. The nested Markov model and the
Gaussian results of §§4.4–6 are not formalized.

Source: https://www.auai.org/uai2018/proceedings/papers/255.pdf#page=5
-/

namespace OpenCausalScience.Papers.ShpitserEtAl2018.MaximalAridProjection

open TianPearl2003.IdentifyRecurrence TianPearl2003.IdentifyReachability
open Shpitser2023.FixedPointObstruction RichardsonEtAl2023.Fixing
open RichardsonEtAl2023.ReachableClosure Tian2004.IntrinsicIdentify

@[expose] public section

variable {n : Nat}

/-! ## Definition 13 -/

/-- `a ∈ pa_G(⟨b⟩_G)`: `a` has a child in the reachable closure of `b`. -/
def parentOfClosure (graph : MixedGraph n) (current : Vertices n) (a b : Fin n) : Bool :=
  (reachableClosure graph current [b]).any fun w => graph.edge a false w true

theorem parentOfClosure_iff {graph : MixedGraph n} {current : Vertices n} {a b : Fin n} :
    parentOfClosure graph current a b = true ↔
      ∃ w ∈ reachableClosure graph current [b], graph.edge a false w true = true :=
  List.any_eq_true

def districtConnectedB (graph : MixedGraph n) (vertices : Vertices n) : Bool :=
  vertices.all fun u => vertices.all fun v => decide (v ∈ district graph vertices u)

theorem districtConnectedB_iff {graph : MixedGraph n} {vertices : Vertices n} :
    districtConnectedB graph vertices = true ↔ DistrictConnected graph vertices := by
  unfold districtConnectedB DistrictConnected
  simp only [List.all_eq_true, decide_eq_true_eq]

/-- Definition 13, directed edges. -/
def projectedArrow (graph : MixedGraph n) (current : Vertices n) (a b : Fin n) : Bool :=
  (a != b) && decide (b ∈ current) && parentOfClosure graph current a b

/-- Definition 13, bidirected edges. -/
def projectedSibling (graph : MixedGraph n) (current : Vertices n) (a b : Fin n) : Bool :=
  (a != b) && decide (a ∈ current) && decide (b ∈ current) &&
    !parentOfClosure graph current a b && !parentOfClosure graph current b a &&
    districtConnectedB graph (reachableClosure graph current [a, b])

theorem projectedSibling_comm (graph : MixedGraph n) (current : Vertices n) (a b : Fin n) :
    projectedSibling graph current a b = projectedSibling graph current b a := by
  have same : reachableClosure graph current [a, b] = reachableClosure graph current [b, a] :=
    reachableClosure_congr_target graph current (fun v => by simp [or_comm])
  unfold projectedSibling
  rw [same, bne_comm]
  ac_rfl

def projectionEdge (graph : MixedGraph n) (current : Vertices n)
    (u : Fin n) (atU : Bool) (v : Fin n) (atV : Bool) : Bool :=
  match atU, atV with
  | false, true => projectedArrow graph current u v
  | true, false => projectedArrow graph current v u
  | true, true => projectedSibling graph current u v
  | false, false => false

/-- SER (2018), Definition 13: the maximal arid projection of the conditional
graph with random vertices `current`. -/
def maximalAridProjection (graph : MixedGraph n) (current : Vertices n) : MixedGraph n where
  edge := projectionEdge graph current
  symmetric u a v b := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · exact projectedSibling_comm graph current u v
  loop_free u a b := by
    cases a <;> cases b <;> simp [projectionEdge, projectedArrow, projectedSibling]
  no_arrow_of_undirected h := by
    simp [projectionEdge] at h

theorem projection_arrow_iff {graph : MixedGraph n} {current : Vertices n} {a b : Fin n} :
    (maximalAridProjection graph current).edge a false b true = true ↔
      a ≠ b ∧ b ∈ current ∧ parentOfClosure graph current a b = true := by
  show projectedArrow graph current a b = true ↔ _
  simp only [projectedArrow, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc]

theorem projection_sibling_iff {graph : MixedGraph n} {current : Vertices n} {a b : Fin n} :
    (maximalAridProjection graph current).edge a true b true = true ↔
      a ≠ b ∧ a ∈ current ∧ b ∈ current ∧ parentOfClosure graph current a b = false ∧
        parentOfClosure graph current b a = false ∧
        DistrictConnected graph (reachableClosure graph current [a, b]) := by
  show projectedSibling graph current a b = true ↔ _
  simp only [projectedSibling, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    Bool.not_eq_true', districtConnectedB_iff, and_assoc]

theorem mixedGraph_ext {first second : MixedGraph n} (same : first.edge = second.edge) :
    first = second := by
  cases first
  cases second
  cases same
  rfl

/-! ## Arid graphs: Propositions 9–11 -/

/-- SER (2018), Proposition 9: a closure `⟨a⟩` larger than `{a}` contains a
sibling of `a`. -/
theorem exists_sibling_in_closure {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {a : Fin n} (present : a ∈ current)
    (proper : ∃ w ∈ reachableClosure graph current [a], w ≠ a) :
    ∃ b ∈ reachableClosure graph current [a], graph.edge a true b true = true := by
  obtain ⟨w, wIn, distinct⟩ := proper
  have aIn := mem_reachableClosure_of_mem (graph := graph) present (List.mem_singleton_self a)
  have connected := singleton_closure_districtConnected (graph := graph) rank ranked present
  have path := (mem_district_iff graph _ a w).mp (connected a aIn w wIn)
  rcases first_step path with same | ⟨b, bIn, sibling, _⟩
  · exact absurd same distinct
  · exact ⟨b, bIn, sibling⟩

/-- SER (2018), Definition 8: no sibling of a vertex is one of its ancestors. -/
def Ancestral (graph : MixedGraph n) : Prop :=
  ∀ a b : Fin n, graph.edge a true b true = true → ¬ descendant graph (List.finRange n) b a

/-- SER (2018), Proposition 10: ancestral graphs are arid. -/
theorem arid_of_ancestral {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (ancestral : Ancestral graph) : Arid graph := by
  apply Classical.byContradiction
  intro notArid
  obtain ⟨v, w, wIn, distinct⟩ := (not_arid_iff graph).mp notArid
  obtain ⟨b, bIn, sibling⟩ :=
    exists_sibling_in_closure rank ranked (List.mem_finRange v) ⟨w, wIn, distinct⟩
  obtain ⟨t, tIn, path⟩ := reaches_target_in_closure rank ranked
    (fun _ fixable => mem_target_of_fixable fixable) bIn
  rw [List.mem_singleton.mp tIn] at path
  exact ancestral v b sibling (Reached.extend_current (reachableClosure_subset graph _ [v]) path)

/-- SER (2018), Proposition 11: an arid graph with two vertices has two fixable
vertices. -/
theorem two_fixable_of_arid {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (arid : Arid graph) {u v : Fin n} (distinct : u ≠ v) :
    ∃ a b, a ≠ b ∧ Fixable graph (List.finRange n) a ∧ Fixable graph (List.finRange n) b := by
  obtain ⟨m, _, highest⟩ := exists_max_rank rank (List.finRange n)
    (List.ne_nil_of_mem (List.mem_finRange u))
  have childless : Fixable graph (List.finRange n) m := by
    refine ⟨List.mem_finRange m, fun w different path _ => ?_⟩
    rcases first_step path with same | ⟨c, _, arrow, _⟩
    · exact different same
    · have up := ranked m c arrow
      have := highest c (List.mem_finRange c)
      omega
  obtain ⟨final, order, members⟩ := (arid_iff_singletons_reachable graph).mp arid m
  cases order with
  | empty =>
    have hu := List.mem_singleton.mp ((members u).mp (List.mem_finRange u))
    have hv := List.mem_singleton.mp ((members v).mp (List.mem_finRange v))
    exact absurd (hu.trans hv.symm) distinct
  | step fixable avoids _ =>
    exact ⟨m, _, fun same => avoids (by rw [← same]; exact List.mem_singleton_self m),
      childless, fixable⟩

/-! ## Propositions 14–17 -/

/-- SER (2018), Proposition 14(i). -/
theorem projection_keeps_arrow {graph : MixedGraph n} {current : Vertices n} {a b : Fin n}
    (present : b ∈ current) (arrow : graph.edge a false b true = true) :
    (maximalAridProjection graph current).edge a false b true = true := by
  refine projection_arrow_iff.mpr ⟨fun same => ?_, present, parentOfClosure_iff.mpr
    ⟨b, mem_reachableClosure_of_mem present (List.mem_singleton_self b), arrow⟩⟩
  subst same
  rw [graph.loop_free] at arrow
  contradiction

/-- In an acyclic graph the closure of two siblings is bidirected-connected. -/
theorem pair_closure_districtConnected {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {a b : Fin n} (aIn : a ∈ current)
    (together : b ∈ district graph (reachableClosure graph current [a, b]) a) :
    DistrictConnected graph (reachableClosure graph current [a, b]) := by
  have aC : a ∈ reachableClosure graph current [a, b] :=
    mem_reachableClosure_of_mem aIn (by simp)
  refine districtConnected_of_fixables rank ranked
    (fun _ fixable => mem_target_of_fixable fixable) (root := a) (fun t member => ?_)
  have cases : t = a ∨ t = b := by simpa using member
  rcases cases with same | same
  · rw [same]
    exact mem_district_self graph aC
  · rw [same]
    exact together

/-- SER (2018), Proposition 14(ii). -/
theorem projection_keeps_sibling {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {a b : Fin n} (aIn : a ∈ current) (bIn : b ∈ current)
    (sibling : graph.edge a true b true = true) :
    (maximalAridProjection graph current).edge a false b true = true ∨
      (maximalAridProjection graph current).edge a true b true = true ∨
      (maximalAridProjection graph current).edge b false a true = true := by
  have distinct : a ≠ b := by
    intro same
    subst same
    rw [graph.loop_free] at sibling
    contradiction
  cases forward : parentOfClosure graph current a b
  · cases backward : parentOfClosure graph current b a
    · have aC : a ∈ reachableClosure graph current [a, b] :=
        mem_reachableClosure_of_mem aIn (by simp)
      have bC : b ∈ reachableClosure graph current [a, b] :=
        mem_reachableClosure_of_mem bIn (by simp)
      have together := (mem_district_iff graph _ a b).mpr
        (.step (.seed aC (beq_iff_eq.mpr rfl)) bC sibling)
      exact .inr (.inl (projection_sibling_iff.mpr ⟨distinct, aIn, bIn, forward, backward,
        pair_closure_districtConnected rank ranked aIn together⟩))
    · exact .inr (.inr (projection_arrow_iff.mpr ⟨Ne.symm distinct, aIn, backward⟩))
  · exact .inl (projection_arrow_iff.mpr ⟨distinct, bIn, forward⟩)

/-- A projected arrow between vertices of a reachable set `S` comes from a
directed path inside `S`. -/
theorem descendant_of_projected_arrow {graph : MixedGraph n} {current S : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (reach : SetReachable graph current S) {a b : Fin n} (aIn : a ∈ S) (bIn : b ∈ S)
    (arrow : (maximalAridProjection graph current).edge a false b true = true) :
    descendant graph S a b := by
  obtain ⟨_, _, parent⟩ := projection_arrow_iff.mp arrow
  obtain ⟨w, wIn, edge⟩ := parentOfClosure_iff.mp parent
  have inside : reachableClosure graph current [b] ⊆ S :=
    reachableClosure_subset_of_reachable reach
      (fun x h => by rw [List.mem_singleton.mp h]; exact bIn)
  obtain ⟨t, tIn, path⟩ := reaches_target_in_closure rank ranked
    (fun _ fixable => mem_target_of_fixable fixable) wIn
  rw [List.mem_singleton.mp tIn] at path
  exact prepend_arrow aIn edge (Reached.extend_current inside path)

theorem descendant_of_projection_within {graph : MixedGraph n} {current S : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (reach : SetReachable graph current S) {a b : Fin n}
    (path : descendant (maximalAridProjection graph current) S a b) :
    descendant graph S a b := by
  induction path with
  | seed present selected => exact .seed present selected
  | step before present arrow ih =>
    exact reached_trans ih
      (descendant_of_projected_arrow rank ranked reach before.in_current present arrow)

theorem projection_descendant {graph : MixedGraph n} {current : Vertices n} {a b : Fin n}
    (path : descendant graph current a b) :
    descendant (maximalAridProjection graph current) current a b := by
  induction path with
  | seed present selected => exact .seed present selected
  | step _ present arrow ih => exact .step ih present (projection_keeps_arrow present arrow)

/-- SER (2018), Proposition 15: directed paths among random vertices are the same
in `G` and `G†`. -/
theorem descendant_projection_iff {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {a b : Fin n} :
    descendant (maximalAridProjection graph current) current a b ↔ descendant graph current a b :=
  ⟨descendant_of_projection_within rank ranked (setReachable_refl graph current),
   projection_descendant⟩

/-- SER (2018), Proposition 16: `G†` is acyclic for the same ranks. -/
theorem projection_ranked {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    ∀ a b, (maximalAridProjection graph current).edge a false b true = true →
      rank a < rank b := by
  intro a b arrow
  obtain ⟨_, _, parent⟩ := projection_arrow_iff.mp arrow
  obtain ⟨w, wIn, edge⟩ := parentOfClosure_iff.mp parent
  obtain ⟨t, tIn, path⟩ := reaches_target_in_closure rank ranked
    (fun _ fixable => mem_target_of_fixable fixable) wIn
  rw [List.mem_singleton.mp tIn] at path
  exact Nat.lt_of_lt_of_le (ranked a w edge) (rank_le_of_descendant ranked path)

/-- SER (2018), Proposition 16: `G†` has at most one edge between two vertices. -/
theorem projection_simple {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (a b : Fin n) :
    ¬ ((maximalAridProjection graph current).edge a false b true = true ∧
        (maximalAridProjection graph current).edge a true b true = true) ∧
      ¬ ((maximalAridProjection graph current).edge a false b true = true ∧
        (maximalAridProjection graph current).edge b false a true = true) := by
  refine ⟨fun ⟨arrow, sibling⟩ => ?_, fun ⟨forward, backward⟩ => ?_⟩
  · have parent := (projection_arrow_iff.mp arrow).2.2
    have notParent := (projection_sibling_iff.mp sibling).2.2.2.1
    rw [parent] at notParent
    contradiction
  · have := projection_ranked rank ranked a b forward
    have := projection_ranked rank ranked b a backward
    omega

/-- SER (2018), Proposition 16: no arrowhead of `G†` points at a fixed vertex. -/
theorem projection_head_random {graph : MixedGraph n} {current : Vertices n} {a b : Fin n}
    {mark : Bool} (edge : (maximalAridProjection graph current).edge a mark b true = true) :
    b ∈ current := by
  cases mark
  · exact (projection_arrow_iff.mp edge).2.1
  · exact (projection_sibling_iff.mp edge).2.2.1

/-- SER (2018), Proposition 17, inside a reachable set `S`: each district of `G†`
lies in a district of `G`. -/
theorem district_of_projection_within {graph : MixedGraph n} {current S : Vertices n}
    (reach : SetReachable graph current S) {u v : Fin n}
    (member : v ∈ district (maximalAridProjection graph current) S u) :
    v ∈ district graph S u := by
  rw [mem_district_iff] at member ⊢
  induction member with
  | seed present selected => exact .seed present selected
  | @step x y before present sibling ih =>
    obtain ⟨_, xCurrent, yCurrent, _, _, connected⟩ := projection_sibling_iff.mp sibling
    have inside : reachableClosure graph current [x, y] ⊆ S :=
      reachableClosure_subset_of_reachable reach (fun z h => by
        have cases : z = x ∨ z = y := by simpa using h
        rcases cases with same | same
        · rw [same]
          exact before.in_current
        · rw [same]
          exact present)
    have xC := mem_reachableClosure_of_mem (graph := graph) xCurrent
      (show x ∈ [x, y] by simp)
    have yC := mem_reachableClosure_of_mem (graph := graph) yCurrent
      (show y ∈ [x, y] by simp)
    have path := (mem_district_iff graph _ x y).mp (connected x xC y yC)
    exact reached_trans ih (Reached.extend_current inside path)

/-- SER (2018), Proposition 17: each district of `G†` lies in a district of `G`. -/
theorem district_of_projection {graph : MixedGraph n} {current : Vertices n} {u v : Fin n}
    (member : v ∈ district (maximalAridProjection graph current) current u) :
    v ∈ district graph current u :=
  district_of_projection_within (setReachable_refl graph current) member

/-! ## Theorem 19 and Corollary 20 -/

/-- A vertex fixable in `G` after reaching `S` is fixable in `G†` after the same
fixings. -/
theorem fixable_in_projection {graph : MixedGraph n} {current S : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (reach : SetReachable graph current S) {r : Fin n} (fixable : Fixable graph S r) :
    Fixable (maximalAridProjection graph current) S r :=
  ⟨fixable.1, fun w distinct directed together => fixable.2 w distinct
    (descendant_of_projection_within rank ranked reach directed)
    (district_of_projection_within reach together)⟩

theorem fixingSequence_in_projection_from {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    ∀ {S : Vertices n} {sequence : List (Fin n)}, SetReachable graph current S →
      FixingSequence graph S sequence →
      FixingSequence (maximalAridProjection graph current) S sequence
  | _, [], _, _ => trivial
  | _, _ :: _, reach, ⟨fixable, tail⟩ =>
    ⟨fixable_in_projection rank ranked reach fixable,
      fixingSequence_in_projection_from rank ranked (setReachable_remove reach fixable) tail⟩

/-- SER (2018), Theorem 19, first part: a valid fixing sequence in `G` is valid,
step by step, in `G†`. -/
theorem fixingSequence_in_projection {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {sequence : List (Fin n)} (valid : FixingSequence graph current sequence) :
    FixingSequence (maximalAridProjection graph current) current sequence :=
  fixingSequence_in_projection_from rank ranked (setReachable_refl graph current) valid

theorem fixingOrder_in_projection {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {target final : Vertices n} (order : FixingOrder graph target current final) :
    FixingOrder (maximalAridProjection graph current) target current final := by
  obtain ⟨sequence, valid, avoids, result⟩ := exists_fixingSequence order
  rw [← result]
  exact fixingSequence_order (fixingSequence_in_projection rank ranked valid) avoids

/-- SER (2018), Theorem 19: a set reachable in `G` is reachable in `G†`. -/
theorem setReachable_in_projection {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {S : Vertices n} (reach : SetReachable graph current S) :
    SetReachable (maximalAridProjection graph current) current S := by
  obtain ⟨final, order, members⟩ := reach
  exact ⟨final, fixingOrder_in_projection rank ranked order, members⟩

private theorem removeArrowheads_edge_inside {graph : MixedGraph n} {fixed : Fin n → Bool}
    {current : Vertices n} (random : ∀ v ∈ current, fixed v = false) {a b : Fin n}
    (aIn : a ∈ current) (bIn : b ∈ current) (x y : Bool) :
    (removeArrowheads graph fixed).edge a x b y = graph.edge a x b y := by
  show (graph.edge a x b y && !(x && fixed a) && !(y && fixed b)) = graph.edge a x b y
  rw [random a aIn, random b bIn]
  simp

/-- Fixability among random vertices ignores arrowheads deleted at other vertices. -/
theorem fixable_removeArrowheads_iff {graph : MixedGraph n} {fixed : Fin n → Bool}
    {current : Vertices n} (random : ∀ v ∈ current, fixed v = false) {v : Fin n} :
    Fixable (removeArrowheads graph fixed) current v ↔ Fixable graph current v := by
  have edges : ∀ x y, ∀ a b, a ∈ current → b ∈ current →
      ((removeArrowheads graph fixed).edge a x b y = true ↔ graph.edge a x b y = true) :=
    fun x y a b aIn bIn => by rw [removeArrowheads_edge_inside random aIn bIn x y]
  have directed : ∀ w, descendant (removeArrowheads graph fixed) current v w ↔
      descendant graph current v w := fun w =>
    ⟨reached_congr_edge (fun a b ha hb => edges false true a b ha hb),
     reached_congr_edge (fun a b ha hb => (edges false true a b ha hb).symm)⟩
  have spouses : ∀ w, w ∈ district (removeArrowheads graph fixed) current v ↔
      w ∈ district graph current v := fun w => by
    rw [mem_district_iff, mem_district_iff]
    exact ⟨reached_congr_edge (fun a b ha hb => edges true true a b ha hb),
      reached_congr_edge (fun a b ha hb => (edges true true a b ha hb).symm)⟩
  constructor
  · rintro ⟨present, all⟩
    exact ⟨present, fun w distinct path together =>
      all w distinct ((directed w).mpr path) ((spouses w).mpr together)⟩
  · rintro ⟨present, all⟩
    exact ⟨present, fun w distinct path together =>
      all w distinct ((directed w).mp path) ((spouses w).mp together)⟩

theorem districtConnected_removeArrowheads {graph : MixedGraph n} {fixed : Fin n → Bool}
    {vertices : Vertices n} (random : ∀ v ∈ vertices, fixed v = false) :
    DistrictConnected (removeArrowheads graph fixed) vertices ↔
      DistrictConnected graph vertices := by
  have edges : ∀ a b, a ∈ vertices → b ∈ vertices →
      ((removeArrowheads graph fixed).edge a true b true = true ↔
        graph.edge a true b true = true) :=
    fun a b aIn bIn => by rw [removeArrowheads_edge_inside random aIn bIn true true]
  have districts : ∀ u w, w ∈ district (removeArrowheads graph fixed) vertices u ↔
      w ∈ district graph vertices u := fun u w => by
    rw [mem_district_iff, mem_district_iff]
    exact ⟨reached_congr_edge edges, reached_congr_edge (fun a b ha hb => (edges a b ha hb).symm)⟩
  exact ⟨fun connected u uIn w wIn => (districts u w).mp (connected u uIn w wIn),
    fun connected u uIn w wIn => (districts u w).mpr (connected u uIn w wIn)⟩

theorem districtConnected_congr {graph : MixedGraph n} {first second : Vertices n}
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    DistrictConnected graph first ↔ DistrictConnected graph second := by
  have districts : ∀ u v, v ∈ district graph first u ↔ v ∈ district graph second u :=
    fun u v => by
      rw [mem_district_iff, mem_district_iff]
      exact reached_congr_current same
  constructor
  · intro connected u uIn v vIn
    exact (districts u v).mp (connected u ((same u).mpr uIn) v ((same v).mpr vIn))
  · intro connected u uIn v vIn
    exact (districts u v).mpr (connected u ((same u).mp uIn) v ((same v).mp vIn))

private theorem fixOutside_removeArrowheads {graph : MixedGraph n} {fixed : Fin n → Bool}
    {keep : Fin n → Bool} :
    ∀ (fuel : Nat) (current : Vertices n), (∀ v ∈ current, fixed v = false) →
      fixOutside (removeArrowheads graph fixed) keep fuel current =
        fixOutside graph keep fuel current
  | 0, _, _ => rfl
  | fuel + 1, current, random => by
    have tests : (fun v => !keep v && fixableB (removeArrowheads graph fixed) current v) =
        (fun v => !keep v && fixableB graph current v) := by
      funext v
      congr 1
      exact Bool.eq_iff_iff.mpr ((fixableB_iff _ _ v).trans
        ((fixable_removeArrowheads_iff random).trans (fixableB_iff _ _ v).symm))
    have same : fixableOutside (removeArrowheads graph fixed) keep current =
        fixableOutside graph keep current := by
      unfold fixableOutside
      rw [tests]
    rw [fixOutside, fixOutside, same]
    cases fixableOutside graph keep current with
    | none => rfl
    | some r =>
      exact fixOutside_removeArrowheads fuel _ (fun v h => random v (List.mem_filter.mp h).1)

theorem reachableClosure_removeArrowheads {graph : MixedGraph n} {fixed : Fin n → Bool}
    {current target : Vertices n} (random : ∀ v ∈ current, fixed v = false) :
    reachableClosure (removeArrowheads graph fixed) current target =
      reachableClosure graph current target :=
  fixOutside_removeArrowheads _ current random

private theorem any_congr_members {first second : Vertices n} {p q : Fin n → Bool}
    (same : ∀ x, x ∈ first ↔ x ∈ second) (agree : ∀ x ∈ first, p x = q x) :
    first.any p = second.any q := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, member, test⟩
    exact ⟨x, (same x).mp member, by rw [← agree x member]; exact test⟩
  · rintro ⟨x, member, test⟩
    exact ⟨x, (same x).mpr member, by rw [agree x ((same x).mpr member)]; exact test⟩

private theorem not_contains {S : Vertices n} {x : Fin n} (outside : x ∉ S) :
    S.contains x = false :=
  Bool.eq_false_iff.mpr (fun h => outside (List.contains_iff_mem.mp h))

/-- SER (2018), Theorem 19, second part: for `S` reachable in `G`, projecting
the graph obtained by fixing the complement of `S` gives the graph obtained by
fixing the complement of `S` in `G†`. -/
theorem projection_after_fixing {graph : MixedGraph n} {current S : Vertices n}
    (reach : SetReachable graph current S) :
    maximalAridProjection (removeArrowheads graph (fun v => !S.contains v)) S =
      removeArrowheads (maximalAridProjection graph current) (fun v => !S.contains v) := by
  have random : ∀ v ∈ S, (fun v => !S.contains v) v = false := fun v h => by
    show (!S.contains v) = false
    rw [List.contains_iff_mem.mpr h]
    rfl
  have inCurrent := setReachable_subset reach
  have closureSame : ∀ T, T ⊆ S → ∀ x,
      x ∈ reachableClosure (removeArrowheads graph (fun v => !S.contains v)) S T ↔
        x ∈ reachableClosure graph current T := by
    intro T inside x
    rw [reachableClosure_removeArrowheads random]
    exact mem_reachableClosure_within reach inside x
  have parentSame : ∀ a b, b ∈ S →
      parentOfClosure (removeArrowheads graph (fun v => !S.contains v)) S a b =
        parentOfClosure graph current a b := by
    intro a b bIn
    unfold parentOfClosure
    refine any_congr_members
      (closureSame [b] (fun x h => by rw [List.mem_singleton.mp h]; exact bIn)) ?_
    intro w member
    have wS : w ∈ S := reachableClosure_subset _ S [b] member
    show (graph.edge a false w true && !(false && !S.contains a) &&
      !(true && !S.contains w)) = graph.edge a false w true
    rw [List.contains_iff_mem.mpr wS]
    simp
  apply mixedGraph_ext
  funext u x v y
  cases x <;> cases y
  · rfl
  · show projectedArrow (removeArrowheads graph (fun v => !S.contains v)) S u v =
      (projectedArrow graph current u v && !(false && !S.contains u) && !(true && !S.contains v))
    by_cases vS : v ∈ S
    · simp only [projectedArrow, parentSame u v vS, decide_eq_true vS,
        decide_eq_true (inCurrent vS), List.contains_iff_mem.mpr vS]
      simp
    · rw [not_contains vS]
      simp [projectedArrow, vS]
  · show projectedArrow (removeArrowheads graph (fun v => !S.contains v)) S v u =
      (projectedArrow graph current v u && !(true && !S.contains u) && !(false && !S.contains v))
    by_cases uS : u ∈ S
    · simp only [projectedArrow, parentSame v u uS, decide_eq_true uS,
        decide_eq_true (inCurrent uS), List.contains_iff_mem.mpr uS]
      simp
    · rw [not_contains uS]
      simp [projectedArrow, uS]
  · show projectedSibling (removeArrowheads graph (fun v => !S.contains v)) S u v =
      (projectedSibling graph current u v && !(true && !S.contains u) &&
        !(true && !S.contains v))
    by_cases both : u ∈ S ∧ v ∈ S
    · obtain ⟨uS, vS⟩ := both
      have pairInside : [u, v] ⊆ S := fun x h => by
        have cases : x = u ∨ x = v := by simpa using h
        rcases cases with same | same
        · rw [same]
          exact uS
        · rw [same]
          exact vS
      have connectedSame :
          districtConnectedB (removeArrowheads graph (fun v => !S.contains v))
            (reachableClosure (removeArrowheads graph (fun v => !S.contains v)) S [u, v]) =
          districtConnectedB graph (reachableClosure graph current [u, v]) := by
        apply Bool.eq_iff_iff.mpr
        rw [districtConnectedB_iff, districtConnectedB_iff,
          districtConnected_removeArrowheads
            (fun x h => random x (reachableClosure_subset _ S _ h))]
        exact districtConnected_congr (closureSame [u, v] pairInside)
      simp only [projectedSibling, parentSame u v vS, parentSame v u uS, connectedSame,
        decide_eq_true uS, decide_eq_true vS, decide_eq_true (inCurrent uS),
        decide_eq_true (inCurrent vS), List.contains_iff_mem.mpr uS,
        List.contains_iff_mem.mpr vS]
      simp
    · by_cases uS : u ∈ S
      · have vS : v ∉ S := fun vS => both ⟨uS, vS⟩
        rw [not_contains vS]
        simp [projectedSibling, vS]
      · rw [not_contains uS]
        simp [projectedSibling, uS]

/-- SER (2018), Corollary 20: `⟨S⟩_{G†} ⊆ ⟨S⟩_G`. -/
theorem reachableClosure_projection_subset {graph : MixedGraph n} {current : Vertices n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    {target : Vertices n} (inside : target ⊆ current) :
    reachableClosure (maximalAridProjection graph current) current target ⊆
      reachableClosure graph current target :=
  reachableClosure_subset_of_reachable
    (setReachable_in_projection rank ranked (setReachable_reachableClosure graph current target))
    (fun _ h => mem_reachableClosure_of_mem (inside h) h)

/-! ## Proposition 21 -/

def Adjacent (graph : MixedGraph n) (a b : Fin n) : Prop :=
  graph.edge a false b true = true ∨ graph.edge b false a true = true ∨
    graph.edge a true b true = true

/-- SER (2018), Definition 12. -/
def DenselyConnected (graph : MixedGraph n) (current : Vertices n) (a b : Fin n) : Prop :=
  a ≠ b ∧ (parentOfClosure graph current a b = true ∨ parentOfClosure graph current b a = true ∨
    DistrictConnected graph (reachableClosure graph current [a, b]))

/-- SER (2018), Definition 12: every densely connected pair of random vertices is
adjacent. -/
def Maximal (graph : MixedGraph n) (current : Vertices n) : Prop :=
  ∀ a ∈ current, ∀ b ∈ current, DenselyConnected graph current a b → Adjacent graph a b

/-- SER (2018), Proposition 21: the projection of an ADMG is arid. -/
theorem projection_arid {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    Arid (maximalAridProjection graph (List.finRange n)) := by
  apply Classical.byContradiction
  intro notArid
  obtain ⟨v, w, wIn, distinct⟩ := (not_arid_iff _).mp notArid
  obtain ⟨b, bIn, sibling⟩ := exists_sibling_in_closure rank (projection_ranked rank ranked)
    (List.mem_finRange v) ⟨w, wIn, distinct⟩
  have bG : b ∈ reachableClosure graph (List.finRange n) [v] :=
    reachableClosure_projection_subset rank ranked (fun x _ => List.mem_finRange x) bIn
  obtain ⟨different, _, _, _, notParent, _⟩ := projection_sibling_iff.mp sibling
  have outside : b ∉ [v] := fun h => different (List.mem_singleton.mp h).symm
  obtain ⟨c, cIn, arrow⟩ := exists_child_in_closure
    (fun _ fixable => mem_target_of_fixable fixable) bG outside
  rw [parentOfClosure_iff.mpr ⟨c, cIn, arrow⟩] at notParent
  contradiction

/-- SER (2018), Proposition 21: the projection of an ADMG is maximal. -/
theorem projection_maximal {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    Maximal (maximalAridProjection graph (List.finRange n)) (List.finRange n) := by
  intro a _ b _ dense
  obtain ⟨distinct, dense⟩ := dense
  have arid := projection_arid (graph := graph) rank ranked
  rcases dense with forward | backward | connected
  · obtain ⟨w, wIn, arrow⟩ := parentOfClosure_iff.mp forward
    rw [(arid b w).mp wIn] at arrow
    exact .inl arrow
  · obtain ⟨w, wIn, arrow⟩ := parentOfClosure_iff.mp backward
    rw [(arid a w).mp wIn] at arrow
    exact .inr (.inl arrow)
  · have pair : [a, b] ⊆ List.finRange n := fun x _ => List.mem_finRange x
    have sub := reachableClosure_projection_subset (graph := graph) rank ranked pair
    have aH : a ∈ reachableClosure (maximalAridProjection graph (List.finRange n))
        (List.finRange n) [a, b] := mem_reachableClosure_of_mem (List.mem_finRange a) (by simp)
    have bH : b ∈ reachableClosure (maximalAridProjection graph (List.finRange n))
        (List.finRange n) [a, b] := mem_reachableClosure_of_mem (List.mem_finRange b) (by simp)
    have togetherH := (mem_district_iff _ _ a b).mp (connected a aH b bH)
    have togetherG := district_of_projection_within
      (setReachable_reachableClosure graph (List.finRange n) [a, b])
      ((mem_district_iff _ _ a b).mpr (Reached.extend_current sub togetherH))
    have connectedG := pair_closure_districtConnected rank ranked (List.mem_finRange a) togetherG
    cases forwardG : parentOfClosure graph (List.finRange n) a b
    · cases backwardG : parentOfClosure graph (List.finRange n) b a
      · exact .inr (.inr (projection_sibling_iff.mpr ⟨distinct, List.mem_finRange a,
          List.mem_finRange b, forwardG, backwardG, connectedG⟩))
      · exact .inr (.inl (projection_arrow_iff.mpr
          ⟨Ne.symm distinct, List.mem_finRange a, backwardG⟩))
    · exact .inl (projection_arrow_iff.mpr ⟨distinct, List.mem_finRange b, forwardG⟩)

/-! ## Lemma 22 -/

/-- SER (2018), Lemma 22: if `w ∈ pa_G(⟨v⟩_G)` and `⟨{v, w}⟩_G` is
bidirected-connected, then `⟨{v, w}⟩_G = ⟨v⟩_G`; in particular `w ∈ ⟨v⟩_G`. -/
theorem pair_closure_eq_of_parent {graph : MixedGraph n} {current : Vertices n} {v w : Fin n}
    (vIn : v ∈ current) (wIn : w ∈ current) (parent : parentOfClosure graph current w v = true)
    (connected : DistrictConnected graph (reachableClosure graph current [v, w])) :
    ∀ x, x ∈ reachableClosure graph current [v, w] ↔ x ∈ reachableClosure graph current [v] := by
  have reachPair := setReachable_reachableClosure graph current [v, w]
  have vPair : v ∈ reachableClosure graph current [v, w] :=
    mem_reachableClosure_of_mem vIn (by simp)
  have wPair : w ∈ reachableClosure graph current [v, w] :=
    mem_reachableClosure_of_mem wIn (by simp)
  have single : [v] ⊆ reachableClosure graph current [v, w] :=
    fun x h => by rw [List.mem_singleton.mp h]; exact vPair
  have within := mem_reachableClosure_within reachPair single
  have order := reachableClosure_order graph (reachableClosure graph current [v, w]) [v]
  generalize same : reachableClosure graph (reachableClosure graph current [v, w]) [v] = D
    at order within
  cases order with
  | empty =>
    intro x
    exact within x
  | @step _ _ r fixable avoids _ =>
    exfalso
    have rPair := mem_target_of_fixable fixable
    have rIsW : r = w := by
      have cases : r = v ∨ r = w := by simpa using rPair
      rcases cases with isV | isW
      · exact absurd (by rw [isV]; exact List.mem_singleton_self v) avoids
      · exact isW
    have fixableW : Fixable graph (reachableClosure graph current [v, w]) w := rIsW ▸ fixable
    obtain ⟨x, xIn, arrow⟩ := parentOfClosure_iff.mp parent
    have xPair : x ∈ reachableClosure graph current [v, w] :=
      reachableClosure_subset_of_reachable reachPair single xIn
    have distinct : x ≠ w := by
      intro same
      rw [same, graph.loop_free] at arrow
      contradiction
    exact fixableW.2 x distinct (.step (.seed wPair (beq_iff_eq.mpr rfl)) xPair arrow)
      (connected w wPair x xPair)

end
end OpenCausalScience.Papers.ShpitserEtAl2018.MaximalAridProjection
