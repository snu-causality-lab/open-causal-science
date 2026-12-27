module
public import OpenCausalScience.Papers.WienobstEtAl2024.FrontdoorSearch

/-! # The two arrival states in Algorithm 1

Wienöbst, van der Zander and Liśkiewicz (2024), Algorithm 1 and Theorem 1.
A child arrival makes its vertex unavailable. A parent arrival can be
processed when that vertex was initially unavailable or has a child
arrival. The latter rule handles the paper's deferred parent visits.

Source: https://arxiv.org/html/2211.16468v4#S3
-/

namespace OpenCausalScience.Papers.WienobstEtAl2024.ForbiddenArrivals

@[expose] public section

open FrontdoorSearch
open MixedGraph (Arrival Reach)

variable {n : Nat}

/-- A possibly empty directed path whose arrows have unblocked tails. -/
inductive ArrowPath (G : DAG n) (blocked : Vertices n) : Fin n → Fin n → Prop
  | refl (u : Fin n) : ArrowPath G blocked u u
  | cons {u v w : Fin n} : blocked u = false → G.edge u v = true →
      ArrowPath G blocked v w → ArrowPath G blocked u w

private theorem ArrowPath.snoc {G : DAG n} {blocked : Vertices n} {u v w : Fin n}
    (path : ArrowPath G blocked u v) (outside : blocked v = false) (edge : G.edge v w = true) :
    ArrowPath G blocked u w := by
  induction path with
  | refl => exact .cons outside edge (.refl _)
  | cons openTail arrow _ ih => exact .cons openTail arrow (ih outside edge)

private theorem ArrowPath.map {G : DAG n} {A B : Vertices n} {u v : Fin n}
    (path : ArrowPath G A u v) (keep : ∀ w, A w = false → B w = false) :
    ArrowPath G B u v := by
  induction path with
  | refl => exact .refl _
  | cons outside edge _ ih => exact .cons (keep _ outside) edge ih

/-- Paths survive both removal of arrows from Z and noncollider blocking by X. -/
def blockedBy (X Z : Vertices n) : Vertices n := fun v => X v || Z v

private theorem ArrowPath.start_outside {G : DAG n} {X Z : Vertices n} {u v : Fin n}
    (path : ArrowPath G (blockedBy X Z) u v) (outside : X v = false) : X u = false := by
  cases path with
  | refl => exact outside
  | cons openTail _ _ => exact (Bool.or_eq_false_iff.mp openTail).1

private theorem from_arrival_to_connection {H : MixedGraph n} {X R : Vertices n}
    {u : Fin n} {state : Arrival n} (reach : Reach (H.Step X) (u, false) state)
    (target : R state.1 = true) (distinct : R u = false) :
    H.WalkConnected (FrontdoorSearch.singleton u) R X := by
  have stepSeed {s : Arrival n} (step : H.Step X (u, false) s) :
      H.Seed (FrontdoorSearch.singleton u) s := by
    obtain ⟨mark, edge, _⟩ := step
    exact ⟨u, mark, by simp [FrontdoorSearch.singleton], edge⟩
  have seeded {s : Arrival n} (leading : Reach (H.Step X) (u, false) s) :
      s = (u, false) ∨ ∃ first, H.Seed (FrontdoorSearch.singleton u) first ∧ Reach (H.Step X) first s := by
    induction leading with
    | refl => exact .inl rfl
    | extend _ step ih =>
      rcases ih with rfl | ⟨first, seed, reached⟩
      · exact .inr ⟨_, stepSeed step, .refl _⟩
      · exact .inr ⟨first, seed, .extend reached step⟩
  rcases seeded reach with rfl | ⟨first, seed, reached⟩
  · simp [distinct] at target
  · exact ⟨first, state, seed, reached, target⟩

private theorem ArrowPath.reverse_reach {G : DAG n} {X Z : Vertices n} {p u : Fin n}
    (path : ArrowPath G (blockedBy X Z) p u) (outside : X u = false) :
    Reach ((cutOutgoing G Z).Step X) (u, false) (p, false) := by
  induction path with
  | refl => exact .refl _
  | @cons p v u openTail edge rest ih =>
    exact .extend (ih outside) ⟨true, by simp [cutOutgoing, edge, (Bool.or_eq_false_iff.mp openTail).2],
      by simpa [MixedGraph.openTurn] using rest.start_outside outside⟩

private theorem ArrowPath.forward_reach {G : DAG n} {X Z : Vertices n} {p y : Fin n}
    (path : ArrowPath G (blockedBy X Z) p y) {s : Arrival n} {mark : Bool}
    (leading : Reach ((cutOutgoing G Z).Step X) s (p, mark)) :
    ∃ m, Reach ((cutOutgoing G Z).Step X) s (y, m) := by
  induction path generalizing mark with
  | refl => exact ⟨_, leading⟩
  | @cons u v _ openTail edge _ ih =>
    have next : Reach ((cutOutgoing G Z).Step X) s (v, true) :=
      .extend leading ⟨false,
        by simp [cutOutgoing, edge, (Bool.or_eq_false_iff.mp openTail).2],
        by simp [MixedGraph.openTurn, (Bool.or_eq_false_iff.mp openTail).1]⟩
    exact ih next

private theorem trek_connection {G : DAG n} {X Z R : Vertices n} {p u y : Fin n}
    (left : ArrowPath G (blockedBy X Z) p u) (right : ArrowPath G (blockedBy X Z) p y)
    (outside : X u = false) (inY : R y = true) (notInY : R u = false) :
    (cutOutgoing G Z).WalkConnected (FrontdoorSearch.singleton u) R X := by
  obtain ⟨mark, reach⟩ := right.forward_reach (left.reverse_reach outside)
  exact from_arrival_to_connection (state := (y, mark)) reach inY notInY

private theorem ancestor_along_arrow_path {G : DAG n} {X Z : Vertices n} {p v : Fin n}
    (path : ArrowPath G (blockedBy X Z) p v) (ancestor : (cutOutgoing G Z).AncestorOf X v) :
    (cutOutgoing G Z).AncestorOf X p := by
  induction path with
  | refl => exact ancestor
  | cons openTail edge _ ih =>
    exact .parent (by simp [cutOutgoing, edge, (Bool.or_eq_false_iff.mp openTail).2]) (ih ancestor)

private theorem arrow_path_to_first_treatment {G : DAG n} {X Z : Vertices n} {p : Fin n}
    (ancestor : (cutOutgoing G Z).AncestorOf X p) :
    ∃ x, X x = true ∧ ArrowPath G (blockedBy (fun _ => false) X) p x := by
  induction ancestor with
  | conditioned inside => exact ⟨_, inside, .refl _⟩
  | @parent p v edge _ ih =>
    cases inside : X p with
    | true => exact ⟨_, inside, .refl _⟩
    | false =>
      obtain ⟨x, inX, rest⟩ := ih
      exact ⟨x, inX, .cons (by simpa [blockedBy] using inside)
        (by simpa [cutOutgoing] using (Bool.and_eq_true_iff.mp edge).1) rest⟩

private theorem fd2_excludes_pivot_ancestor {G : DAG n} {X Z : Vertices n} {p z : Fin n}
    (toZ : ArrowPath G (blockedBy X Z) p z)
    (fd2 : TreatmentSeparated G X (FrontdoorSearch.singleton z)) (zOutside : X z = false)
    (ancestor : (cutOutgoing G Z).AncestorOf X p) : False := by
  obtain ⟨x, inside, toX⟩ := arrow_path_to_first_treatment ancestor
  have inZ : FrontdoorSearch.singleton z z = true := by simp [FrontdoorSearch.singleton]
  have notZ : FrontdoorSearch.singleton z x = false := by
    have different : x ≠ z := fun same => by subst x; simp [zOutside] at inside
    simp [FrontdoorSearch.singleton, different]
  have toZ' : ArrowPath G (blockedBy (fun _ => false) X) p z :=
    toZ.map fun _ outside => by simpa [blockedBy] using (Bool.or_eq_false_iff.mp outside).1
  have connected := trek_connection toX toZ' rfl inZ notZ
  obtain ⟨first, last, ⟨src, mark, same, edge⟩, reach, target⟩ := connected
  have exactSrc : src = x := by simpa [FrontdoorSearch.singleton] using same
  subst src
  exact fd2 ⟨first, last, ⟨x, mark, inside, edge⟩, reach, target⟩

private theorem false_arrival_outside {G : DAG n} {X Z Y : Vertices n} {s final : Arrival n}
    {visited : List (Fin n)} (path : (cutOutgoing G Z).ActiveWalk X s visited final)
    (tail : s.2 = false) (inY : Y final.1 = true) (outside : Disjoint Y X) : X s.1 = false := by
  cases path with
  | nil => exact outside _ inY
  | cons step _ =>
    obtain ⟨outgoing, _, openTurn⟩ := step
    simpa [MixedGraph.openTurn, tail] using openTurn

private def TrekPrefix (G : DAG n) (X Z : Vertices n) (z : Fin n) (state : Arrival n) : Prop :=
  if state.2 then
    ∃ p, ArrowPath G (blockedBy X Z) p z ∧ ArrowPath G (blockedBy X Z) p state.1
  else
    ArrowPath G (blockedBy X Z) state.1 z

private theorem walk_from_mediator_yields_trek {G : DAG n} {X Z Y : Vertices n}
    {z : Fin n} {s final : Arrival n} {visited : List (Fin n)}
    (walk : (cutOutgoing G Z).ActiveWalk X s visited final)
    (leading : TrekPrefix G X Z z s) (fd2 : TreatmentSeparated G X (FrontdoorSearch.singleton z))
    (zOutside : X z = false) (inY : Y final.1 = true) (outside : Disjoint Y X) :
    ∃ p, ArrowPath G (blockedBy X Z) p z ∧ ArrowPath G (blockedBy X Z) p final.1 := by
  induction walk with
  | nil =>
    rename_i state
    cases mark : state.2
    · exact ⟨_, by simpa [TrekPrefix, mark] using leading, .refl _⟩
    · simpa [TrekPrefix, mark] using leading
  | @cons state next _ _ step rest ih =>
    obtain ⟨outgoing, edge, turn⟩ := step
    obtain ⟨v, incoming⟩ := state
    obtain ⟨w, nextMark⟩ := next
    refine ih ?_ inY
    cases incoming <;> cases outgoing <;> cases nextMark <;>
      simp [cutOutgoing, TrekPrefix, MixedGraph.openTurn] at edge turn leading ⊢
    · exact ⟨v, leading, .cons (Bool.or_eq_false_iff.mpr ⟨turn, edge.2⟩) edge.1 (.refl _)⟩
    · exact .cons (Bool.or_eq_false_iff.mpr
          ⟨false_arrival_outside rest rfl inY outside, edge.2⟩) edge.1 leading
    · obtain ⟨p, toZ, toV⟩ := leading
      exact ⟨p, toZ, toV.snoc (Bool.or_eq_false_iff.mpr ⟨turn, edge.2⟩) edge.1⟩
    · obtain ⟨p, toZ, toV⟩ := leading
      exact (fd2_excludes_pivot_ancestor toZ fd2 zOutside (ancestor_along_arrow_path toV turn)).elim

/-- Under FD(2), FD(3) connections from a retained mediator have a
collider-free trek in the graph with treatment vertices skipped. -/
theorem fd3_connection_yields_trek {G : DAG n} {X Y Z : Vertices n} {z : Fin n}
    (retained : Z z = true) (zOutside : X z = false) (fd2 : TreatmentSeparated G X (FrontdoorSearch.singleton z))
    (outside : Disjoint Y X) (connected : (cutOutgoing G Z).WalkConnected (FrontdoorSearch.singleton z) Y X) :
    ∃ p y, Y y = true ∧ ArrowPath G (blockedBy X Z) p z ∧ ArrowPath G (blockedBy X Z) p y := by
  obtain ⟨first, final, ⟨source, outgoing, same, edge⟩, reach, inY⟩ := connected
  have source_eq : source = z := by simpa [FrontdoorSearch.singleton] using same
  subst source
  obtain ⟨visited, walk⟩ := MixedGraph.reachable_iff_active_walk.mp reach
  obtain ⟨p, firstMark⟩ := first
  have firstMarkTail : firstMark = false := by
    cases outgoing <;> cases firstMark <;> simp [cutOutgoing, retained] at edge ⊢
  subst firstMark
  have arrow : G.edge p z = true ∧ Z p = false := by
    cases outgoing <;> simp_all [cutOutgoing]
  have firstOutside := false_arrival_outside walk rfl inY outside
  have leading : TrekPrefix G X Z z (p, false) :=
    .cons (Bool.or_eq_false_iff.mpr ⟨firstOutside, arrow.2⟩) arrow.1 (.refl _)
  obtain ⟨pivot, toZ, toY⟩ := walk_from_mediator_yields_trek walk leading fd2 zOutside inY outside
  exact ⟨pivot, final.1, inY, toZ, toY⟩

/-- The least closure of the visits in Algorithm 1. The mark is true for
a child arrival (inc) and false for a parent arrival (out). The two parent
rules distinguish an initially forbidden vertex from a deferred visit
unlocked by reaching that vertex as a child. -/
inductive Arrived (G : DAG n) (X Y initial : Vertices n) : Arrival n → Prop
  | seed {y : Fin n} : Y y = true → Arrived G X Y initial (y, false)
  | child {v w : Fin n} {mark : Bool} : Arrived G X Y initial (v, mark) →
      X v = false → G.edge v w = true → Arrived G X Y initial (w, true)
  | parentInitiallyForbidden {v w : Fin n} : Arrived G X Y initial (v, false) →
      X v = false → G.edge w v = true → initial w = false → Arrived G X Y initial (w, false)
  | parentAfterChildArrival {v w : Fin n} : Arrived G X Y initial (v, false) →
      X v = false → G.edge w v = true → Arrived G X Y initial (w, true) →
      Arrived G X Y initial (w, false)

private def VisitWitness (G : DAG n) (X Y Z : Vertices n) (state : Arrival n) : Prop :=
  Z state.1 = false ∧ (X state.1 = false →
    if state.2 then
      ∃ p y, Y y = true ∧ ArrowPath G (blockedBy X Z) p state.1 ∧
        ArrowPath G (blockedBy X Z) p y
    else
      ∃ y, Y y = true ∧ ArrowPath G (blockedBy X Z) state.1 y)

private theorem eligible_endpoint_exclusions {G : DAG n} {X Y R Z : Vertices n}
    (eligible : Eligible G X Y R Z) {v : Fin n} (inZ : Z v = true) :
    X v = false ∧ Y v = false := by
  have inside := eligible.1 v inZ
  simpa [admissible] using (Bool.and_eq_true_iff.mp inside).2

private theorem keeps_child_witness {G : DAG n} {X Y R Z : Vertices n}
    {v w : Fin n} {mark : Bool}
    (prior : VisitWitness G X Y Z (v, mark)) (outside : X v = false) (edge : G.edge v w = true)
    (eligible : Eligible G X Y R Z) :
    VisitWitness G X Y Z (w, true) := by
  have unblocked : blockedBy X Z v = false :=
    Bool.or_eq_false_iff.mpr ⟨outside, prior.1⟩
  have trek : ∃ p y, Y y = true ∧ ArrowPath G (blockedBy X Z) p w ∧
      ArrowPath G (blockedBy X Z) p y := by
    have old := prior.2 outside
    cases mark
    · obtain ⟨y, inY, toY⟩ := old
      exact ⟨v, y, inY, .cons unblocked edge (.refl _), toY⟩
    · obtain ⟨p, y, inY, toV, toY⟩ := old
      exact ⟨p, y, inY, toV.snoc unblocked edge, toY⟩
  refine ⟨?_, fun _ => trek⟩
  cases atW : Z w with
  | false => rfl
  | true =>
    obtain ⟨xDisjoint, yDisjoint⟩ := eligible_endpoint_exclusions eligible atW
    obtain ⟨p, y, inY, toW, toY⟩ := trek
    obtain ⟨first, last, ⟨source, mark, same, arrow⟩, reach, target⟩ :=
      trek_connection toW toY xDisjoint inY yDisjoint
    have source_eq : source = w := by simpa [FrontdoorSearch.singleton] using same
    subst source
    exact (eligible.2.2 ⟨first, last, ⟨w, mark, atW, arrow⟩, reach, target⟩).elim

private theorem keeps_parent_witness {G : DAG n} {X Y Z : Vertices n} {v w : Fin n}
    (prior : VisitWitness G X Y Z (v, false)) (outside : X v = false)
    (edge : G.edge w v = true) (forbidden : Z w = false) :
    VisitWitness G X Y Z (w, false) := by
  refine ⟨forbidden, fun atW => ?_⟩
  obtain ⟨y, inY, toY⟩ := prior.2 outside
  exact ⟨y, inY, .cons (Bool.or_eq_false_iff.mpr ⟨atW, forbidden⟩) edge toY⟩

private theorem visit_witness {G : DAG n} {X Y R Z : Vertices n} {state : Arrival n}
    (eligible : Eligible G X Y R Z)
    (arrived : Arrived G X Y (members (treatmentCandidates G X Y R)) state) :
    VisitWitness G X Y Z state := by
  have inner := included_in_treatment eligible.1 eligible.2.1
  induction arrived with
  | @seed y inY =>
    refine ⟨?_, fun _ => ⟨y, inY, .refl _⟩⟩
    cases inside : Z y
    · rfl
    · have := (eligible_endpoint_exclusions eligible inside).2
      simp_all
  | child _ outside edge ih => exact keeps_child_witness ih outside edge eligible
  | @parentInitiallyForbidden v w _ outside edge initiallyOut ih =>
    apply keeps_parent_witness ih outside edge
    cases atW : Z w
    · rfl
    · have := inner w atW
      simp_all
  | parentAfterChildArrival _ outside edge _ ih childIH =>
    exact keeps_parent_witness ih outside edge childIH.1

/-- A vertex visited in either arrival state cannot be in any FD(2)–FD(3)
solution contained in the allowed set. -/
theorem arrived_excludes_eligible {G : DAG n} {X Y R Z : Vertices n} {state : Arrival n}
    (eligible : Eligible G X Y R Z)
    (arrived : Arrived G X Y (members (treatmentCandidates G X Y R)) state) :
    Z state.1 = false :=
  (visit_witness eligible arrived).1

/-- The complement of the two-state closure in the initial FD(2) candidates. -/
noncomputable def arrivalCandidates (G : DAG n) (X Y R : Vertices n) : Vertices n := by
  classical
  let initial := members (treatmentCandidates G X Y R)
  exact fun v => initial v && !decide (Arrived G X Y initial (v, true))

theorem arrival_candidates_mem {G : DAG n} {X Y R : Vertices n} {v : Fin n} :
    arrivalCandidates G X Y R v = true ↔
      v ∈ treatmentCandidates G X Y R ∧
        ¬ Arrived G X Y (members (treatmentCandidates G X Y R)) (v, true) := by
  classical
  simp [arrivalCandidates, mem_members]

private theorem parent_arrivals_along_path {G : DAG n} {X Y R : Vertices n} {p y : Fin n}
    (toY : ArrowPath G (blockedBy X (arrivalCandidates G X Y R)) p y)
    (inY : Y y = true) (outside : X y = false) :
    Arrived G X Y (members (treatmentCandidates G X Y R)) (p, false) := by
  induction toY with
  | refl => exact .seed inY
  | @cons u v _ unblocked arrow rest ih =>
    have opposite := (Bool.or_eq_false_iff.mp unblocked).2
    have vOutside := rest.start_outside outside
    cases initiallyIn : members (treatmentCandidates G X Y R) u
    · exact .parentInitiallyForbidden (ih inY outside) vOutside arrow initiallyIn
    · have intoChild : Arrived G X Y (members (treatmentCandidates G X Y R)) (u, true) := by
        apply Classical.byContradiction
        intro excluded
        have inCandidates := arrival_candidates_mem.mpr ⟨(mem_members _ _).mp initiallyIn, excluded⟩
        simp_all
      exact .parentAfterChildArrival (ih inY outside) vOutside arrow intoChild

private theorem child_arrivals_along_path {G : DAG n} {X Y R : Vertices n} {p z : Fin n}
    (toZ : ArrowPath G (blockedBy X (arrivalCandidates G X Y R)) p z) {mark : Bool}
    (start : Arrived G X Y (members (treatmentCandidates G X Y R)) (p, mark)) :
    p = z ∨ Arrived G X Y (members (treatmentCandidates G X Y R)) (z, true) := by
  induction toZ generalizing mark with
  | refl => exact .inl rfl
  | cons unblocked arrow _ ih =>
    have visit := Arrived.child start (Bool.or_eq_false_iff.mp unblocked).1 arrow
    rcases ih visit with rfl | arrived
    · exact .inr visit
    · exact .inr arrived

private theorem arrival_candidates_eligible (G : DAG n) (X Y R : Vertices n)
    (outside : Disjoint Y X) : Eligible G X Y R (arrivalCandidates G X Y R) := by
  have initial : Included (arrivalCandidates G X Y R) (members (treatmentCandidates G X Y R)) :=
    fun _ inside => (mem_members _ _).mpr (arrival_candidates_mem.mp inside).1
  obtain ⟨allowed, fd2⟩ := treatment_of_included initial
  refine ⟨allowed, fd2, ?_⟩
  rintro ⟨first, last, ⟨z, outgoing, retained, edge⟩, reach, inY⟩
  obtain ⟨initiallyIn, notArrived⟩ := arrival_candidates_mem.mp retained
  obtain ⟨admitted, separated⟩ := (mem_treatment_candidates G X Y R z).mp initiallyIn
  have exclusions : X z = false ∧ Y z = false := by
    simpa [admissible] using (Bool.and_eq_true_iff.mp admitted).2
  have violation : (cutOutgoing G (arrivalCandidates G X Y R)).WalkConnected
      (FrontdoorSearch.singleton z) Y X :=
    ⟨first, last, ⟨z, outgoing, by simp [FrontdoorSearch.singleton], edge⟩, reach, inY⟩
  obtain ⟨p, y, outcome, toZ, toY⟩ :=
    fd3_connection_yields_trek retained exclusions.1 separated outside violation
  have arrived := parent_arrivals_along_path toY outcome (outside y outcome)
  rcases child_arrivals_along_path toZ arrived with rfl | reached
  · cases toY with
    | refl => simp_all
    | cons unblocked _ _ =>
      have excluded := (Bool.or_eq_false_iff.mp unblocked).2
      simp_all
  · exact notArrived reached

/-- Algorithm 1's arrival closure removes exactly the vertices outside
the greatest set satisfying FD(2) and FD(3). -/
theorem greatest_candidates_iff_not_arrived (G : DAG n) (X Y R : Vertices n)
    (outside : Disjoint Y X) (v : Fin n) :
    greatestCandidates G X Y R v = true ↔
      v ∈ treatmentCandidates G X Y R ∧
        ¬ Arrived G X Y (members (treatmentCandidates G X Y R)) (v, true) := by
  constructor
  · intro inside
    have eligible := greatest_candidates_eligible G X Y R
    refine ⟨(mem_members _ _).mp (included_in_treatment eligible.1 eligible.2.1 v inside), ?_⟩
    intro arrived
    have excluded := arrived_excludes_eligible eligible arrived
    simp_all
  · intro remains
    exact eligible_included_in_greatest (arrival_candidates_eligible G X Y R outside) v
      (arrival_candidates_mem.mpr remains)

end

end OpenCausalScience.Papers.WienobstEtAl2024.ForbiddenArrivals
