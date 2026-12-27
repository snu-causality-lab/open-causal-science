module
public import OpenCausalScience.Graph.MixedSeparation
public import OpenCausalScience.Papers.JeongEtAl2022.Lemma4

/-! # Constrained front-door search

Wienöbst, van der Zander and Liśkiewicz (2024), Theorem 2 and Algorithm 2.
FD(2) filters individual candidates. FD(3) admits a greatest subset among
those candidates because deleting additional outgoing edges never creates
an active path. A finite elimination search computes this subset. The final
directed search checks FD(1), and the required set is tested by inclusion.

Source: https://arxiv.org/html/2211.16468v4#S3
-/

namespace OpenCausalScience.Papers.WienobstEtAl2024.FrontdoorSearch

@[expose] public section

open FrontDoorPathBlocking

variable {n : Nat}

abbrev Vertices (n : Nat) := Fin n → Bool

def Included (A B : Vertices n) : Prop :=
  ∀ v, A v = true → B v = true

def Disjoint (A B : Vertices n) : Prop :=
  ∀ v, A v = true → B v = false

def admissible (X Y R : Vertices n) : Vertices n :=
  fun v => R v && (!X v && !Y v)

def members (vertices : List (Fin n)) : Vertices n := vertices.contains

theorem mem_members (vertices : List (Fin n)) (v : Fin n) :
    members vertices v = true ↔ v ∈ vertices := by
  simp [members]

def singleton (v : Fin n) : Vertices n := fun w => w == v

private theorem singleton_self (v : Fin n) : singleton v v = true := by
  simp [singleton]

private theorem singleton_included {v : Fin n} {S : Vertices n} (inside : S v = true) :
    Included (singleton v) S := by
  intro w same
  simpa [singleton] using (beq_iff_eq.mp same : w = v) ▸ inside

/-- Interpret a DAG as a marked graph after removing arrows out of the cut set. -/
def cutOutgoing (G : DAG n) (S : Vertices n) : MixedGraph n where
  edge u a v b :=
    match a, b with
    | false, true => G.edge u v && !S u
    | true, false => G.edge v u && !S v
    | _, _ => false
  symmetric u a v b := by cases a <;> cases b <;> rfl
  loop_free u a b := by
    have noLoop : G.edge u u = false := by
      cases h : G.edge u u with
      | false => rfl
      | true => exact (Nat.lt_irrefl _ (G.edge_increases u u h)).elim
    cases a <;> cases b <;> simp [noLoop]
  no_arrow_of_undirected noLine := by simp at noLine

private theorem cut_edge_mono (G : DAG n) {A B : Vertices n} (included : Included A B)
    {u v : Fin n} {a b : Bool} (edge : (cutOutgoing G B).edge u a v b = true) :
    (cutOutgoing G A).edge u a v b = true := by
  have keep (w : Fin n) (outside : B w = false) : A w = false := by
    cases inside : A w with
    | false => rfl
    | true => have := included w inside; simp_all
  cases a <;> cases b <;> simp [cutOutgoing] at edge ⊢
  · exact ⟨edge.1, keep _ edge.2⟩
  · exact ⟨edge.1, keep _ edge.2⟩

private theorem cut_ancestor_mono (G : DAG n) {A B X : Vertices n} (included : Included A B)
    {v : Fin n} (ancestor : (cutOutgoing G B).AncestorOf X v) :
    (cutOutgoing G A).AncestorOf X v := by
  induction ancestor with
  | conditioned given => exact .conditioned given
  | parent edge _ ih => exact .parent (cut_edge_mono G included edge) ih

private theorem cut_step_mono (G : DAG n) {A B X : Vertices n} (included : Included A B)
    {s t : MixedGraph.Arrival n} (step : (cutOutgoing G B).Step X s t) :
    (cutOutgoing G A).Step X s t := by
  obtain ⟨outgoing, edge, turn⟩ := step
  refine ⟨outgoing, cut_edge_mono G included edge, ?_⟩
  unfold MixedGraph.openTurn at turn ⊢
  split at turn <;> rename_i mode
  · simp only [ite_eq_left mode]
    exact cut_ancestor_mono G included turn
  · simp only [ite_eq_right mode]
    exact turn

private theorem cut_reach_mono (G : DAG n) {A B X : Vertices n} (included : Included A B)
    {s t : MixedGraph.Arrival n} (reach : MixedGraph.Reach ((cutOutgoing G B).Step X) s t) :
    MixedGraph.Reach ((cutOutgoing G A).Step X) s t := by
  induction reach with
  | refl => exact .refl _
  | extend _ step ih => exact .extend ih (cut_step_mono G included step)

/-- Removing more outgoing arrows can only destroy a fixed endpoint connection. -/
theorem cut_connection_mono (G : DAG n) {A B L R X : Vertices n}
    (included : Included A B) (connected : (cutOutgoing G B).WalkConnected L R X) :
    (cutOutgoing G A).WalkConnected L R X := by
  obtain ⟨first, last, ⟨source, outgoing, active, edge⟩, reach, inside⟩ := connected
  exact ⟨first, last, ⟨source, outgoing, active, cut_edge_mono G included edge⟩,
    cut_reach_mono G included reach, inside⟩

private theorem left_connection_mono (G : MixedGraph n) {L A R X : Vertices n}
    (included : Included L A) (connected : G.WalkConnected L R X) :
    G.WalkConnected A R X := by
  obtain ⟨first, last, ⟨source, outgoing, active, edge⟩, reach, inside⟩ := connected
  exact ⟨first, last, ⟨source, outgoing, included _ active, edge⟩, reach, inside⟩

private theorem left_connection_iff (G : MixedGraph n) (L R X : Vertices n) :
    G.WalkConnected L R X ↔ ∃ v, L v = true ∧ G.WalkConnected (singleton v) R X := by
  constructor
  · rintro ⟨first, last, ⟨source, outgoing, active, edge⟩, reach, inside⟩
    exact ⟨source, active, first, last, ⟨source, outgoing, singleton_self _, edge⟩, reach, inside⟩
  · rintro ⟨v, inside, connected⟩
    exact left_connection_mono G (singleton_included inside) connected

private theorem right_connection_iff (G : MixedGraph n) (L R X : Vertices n) :
    G.WalkConnected L R X ↔ ∃ v, R v = true ∧ G.WalkConnected L (singleton v) X := by
  constructor
  · rintro ⟨first, last, seed, reach, inside⟩
    exact ⟨last.1, inside, first, last, seed, reach, singleton_self _⟩
  · rintro ⟨v, inside, first, last, seed, reach, same⟩
    exact ⟨first, last, seed, reach, singleton_included inside _ same⟩

/-- FD(2) in G with outgoing treatment arrows removed. -/
def TreatmentSeparated (G : DAG n) (X Z : Vertices n) : Prop :=
  ¬ (cutOutgoing G X).WalkConnected X Z (fun _ => false)

/-- FD(3) in G with outgoing mediator arrows removed. -/
def OutcomeSeparated (G : DAG n) (X Y Z : Vertices n) : Prop :=
  ¬ (cutOutgoing G Z).WalkConnected Z Y X

/-- FD(1) is the absence of a directed treatment-to-outcome path avoiding Z. -/
def Intercepts (G : DAG n) (X Y Z : Vertices n) : Prop :=
  ∀ x y, X x = true → Y y = true → ¬ DirectedWalkAvoiding G Z x y

/-- The consistency conditions used in the first two steps of Algorithm 2. -/
def Eligible (G : DAG n) (X Y R Z : Vertices n) : Prop :=
  Included Z (admissible X Y R) ∧ TreatmentSeparated G X Z ∧ OutcomeSeparated G X Y Z

/-- The front-door criterion with required and allowed vertices. -/
def IsFrontdoorSet (G : DAG n) (X Y I R Z : Vertices n) : Prop :=
  Included I Z ∧ Eligible G X Y R Z ∧ Intercepts G X Y Z

/-- The outgoing-arrow FD(2) test has the usual simple-path meaning. -/
theorem treatment_separated_iff_no_path (G : DAG n) (X Z : Vertices n)
    (disjoint : Disjoint X Z) :
    TreatmentSeparated G X Z ↔ ¬ (cutOutgoing G X).PathConnected X Z (fun _ => false) :=
  not_congr ((cutOutgoing G X).walkConnected_iff_pathConnected X Z (fun _ => false)
    (fun _ _ => rfl) disjoint)

/-- The outgoing-arrow FD(3) test has the usual simple-path meaning. -/
theorem outcome_separated_iff_no_path (G : DAG n) (X Y Z : Vertices n)
    (outside : Disjoint Z X) (disjoint : Disjoint Z Y) :
    OutcomeSeparated G X Y Z ↔ ¬ (cutOutgoing G Z).PathConnected Z Y X :=
  not_congr ((cutOutgoing G Z).walkConnected_iff_pathConnected Z Y X outside disjoint)

/-- Candidates satisfying the allowed-set restriction and FD(2). -/
def treatmentCandidates (G : DAG n) (X Y R : Vertices n) : List (Fin n) :=
  (List.finRange n).filter fun v =>
    admissible X Y R v && (cutOutgoing G X).mSeparated X (singleton v) (fun _ => false)

theorem mem_treatment_candidates (G : DAG n) (X Y R : Vertices n) (v : Fin n) :
    v ∈ treatmentCandidates G X Y R ↔
      admissible X Y R v = true ∧ TreatmentSeparated G X (singleton v) := by
  simp [treatmentCandidates, TreatmentSeparated, MixedGraph.m_separated_iff_no_walk]

theorem treatment_of_included {G : DAG n} {X Y R Z : Vertices n}
    (inside : Included Z (members (treatmentCandidates G X Y R))) :
    Included Z (admissible X Y R) ∧ TreatmentSeparated G X Z := by
  have pointwise (v : Fin n) (inZ : Z v = true) :=
    (mem_treatment_candidates G X Y R v).mp ((mem_members _ _).mp (inside v inZ))
  refine ⟨fun v inZ => (pointwise v inZ).1, ?_⟩
  intro connected
  obtain ⟨v, inZ, active⟩ := (right_connection_iff _ _ _ _).mp connected
  exact (pointwise v inZ).2 active

theorem included_in_treatment {G : DAG n} {X Y R Z : Vertices n}
    (allowed : Included Z (admissible X Y R)) (separated : TreatmentSeparated G X Z) :
    Included Z (members (treatmentCandidates G X Y R)) := by
  intro v inside
  apply (mem_members _ _).mpr
  apply (mem_treatment_candidates _ _ _ _ _).mpr
  exact ⟨allowed v inside, fun active =>
    separated ((right_connection_iff _ _ _ _).mpr ⟨v, inside, active⟩)⟩

def prune (G : DAG n) (X Y : Vertices n) (current : List (Fin n)) : List (Fin n) :=
  let graph := cutOutgoing G (members current)
  current.filter fun v => graph.mSeparated (singleton v) Y X

private theorem mem_prune {G : DAG n} {X Y : Vertices n} {current : List (Fin n)} {v : Fin n} :
    v ∈ prune G X Y current ↔ v ∈ current ∧
      ¬ (cutOutgoing G (members current)).WalkConnected (singleton v) Y X := by
  simp [prune, MixedGraph.m_separated_iff_no_walk]

private theorem prune_length_lt (G : DAG n) (X Y : Vertices n) (current : List (Fin n))
    (changed : prune G X Y current ≠ current) : (prune G X Y current).length < current.length := by
  have sub : (prune G X Y current).Sublist current := List.filter_sublist
  exact Nat.lt_of_le_of_ne sub.length_le (fun equal => changed (sub.eq_of_length equal))

def eliminate (G : DAG n) (X Y : Vertices n) (current : List (Fin n)) : List (Fin n) :=
  if _fixed : prune G X Y current = current then current
  else eliminate G X Y (prune G X Y current)
termination_by current.length
decreasing_by exact prune_length_lt G X Y current _fixed

private theorem eliminate_properties (G : DAG n) (X Y : Vertices n) (current : List (Fin n)) :
    Included (members (eliminate G X Y current)) (members current) ∧
    OutcomeSeparated G X Y (members (eliminate G X Y current)) ∧
    ∀ Z, Included Z (members current) → OutcomeSeparated G X Y Z →
      Included Z (members (eliminate G X Y current)) := by
  induction current using eliminate.induct G X Y with
  | case1 current fixed =>
    rw [eliminate, dite_eq_left fixed]
    refine ⟨fun _ h => h, ?_, fun _ included _ => included⟩
    intro connected
    obtain ⟨v, inside, path⟩ := (left_connection_iff _ _ _ _).mp connected
    have mem := (mem_members _ _).mp inside
    rw [← fixed] at mem
    exact (mem_prune.mp mem).2 path
  | case2 current changed ih =>
    rw [eliminate, dite_eq_right changed]
    refine ⟨?_, ih.2.1, ?_⟩
    · intro v inside
      exact (mem_members _ _).mpr
        (mem_prune.mp ((mem_members _ _).mp (ih.1 v inside))).1
    · intro Z included sep
      apply ih.2.2 Z _ sep
      intro v inside
      apply (mem_members _ _).mpr
      apply mem_prune.mpr
      refine ⟨(mem_members _ _).mp (included v inside), fun active => sep ?_⟩
      exact (left_connection_iff _ _ _ _).mpr ⟨v, inside, cut_connection_mono G included active⟩

/-- The greatest allowed set satisfying FD(2) and FD(3), i.e. the paper's Z(ii). -/
def greatestCandidates (G : DAG n) (X Y R : Vertices n) : Vertices n :=
  members (eliminate G X Y (treatmentCandidates G X Y R))

theorem greatest_candidates_eligible (G : DAG n) (X Y R : Vertices n) :
    Eligible G X Y R (greatestCandidates G X Y R) := by
  have spec := eliminate_properties G X Y (treatmentCandidates G X Y R)
  exact ⟨(treatment_of_included spec.1).1, (treatment_of_included spec.1).2, spec.2.1⟩

theorem eligible_included_in_greatest {G : DAG n} {X Y R Z : Vertices n}
    (eligible : Eligible G X Y R Z) : Included Z (greatestCandidates G X Y R) :=
  (eliminate_properties G X Y (treatmentCandidates G X Y R)).2.2 Z
    (included_in_treatment eligible.1 eligible.2.1) eligible.2.2

private theorem avoiding_mono {G : DAG n} {A B : Vertices n} (included : Included A B)
    {x y : Fin n} (walk : DirectedWalkAvoiding G B x y) : DirectedWalkAvoiding G A x y := by
  have outside (v : Fin n) (outB : B v = false) : A v = false := by
    cases inA : A v with
    | false => rfl
    | true => have := included v inA; simp_all
  induction walk with
  | single edge outX outY => exact .single edge (outside _ outX) (outside _ outY)
  | extend _ edge outY ih => exact .extend ih edge (outside _ outY)

theorem intercepts_mono {G : DAG n} {X Y A B : Vertices n}
    (included : Included A B) (intercepts : Intercepts G X Y A) : Intercepts G X Y B :=
  fun x y inX inY walk => intercepts x y inX inY (avoiding_mono included walk)

def directedSuccessors (G : DAG n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (G.edge v)

private theorem directed_walk_iff_reach {G : DAG n} {x y : Fin n} :
    MixedGraph.Reach (fun a b => b ∈ directedSuccessors G a) x y ↔
      x = y ∨ G.DirectedWalk x y := by
  constructor
  · intro reach
    induction reach with
    | refl => exact .inl rfl
    | extend _ step ih =>
      have arrow := (List.mem_filter.mp step).2
      rcases ih with rfl | walk
      · exact .inr (.single arrow)
      · exact .inr (.extend walk arrow)
  · rintro (rfl | walk)
    · exact .refl _
    · induction walk with
      | single arrow => exact .extend (.refl _) (List.mem_filter.mpr ⟨List.mem_finRange _, arrow⟩)
      | extend _ arrow ih => exact .extend ih (List.mem_filter.mpr ⟨List.mem_finRange _, arrow⟩)

/-- Directed reachability from X outside Z. The search never uses arrows incident to Z. -/
def intercepts? (G : DAG n) (X Y Z : Vertices n) : Bool :=
  let starts := (List.finRange n).filter fun v => X v && !Z v
  let visited := MixedGraph.exploreStack (directedSuccessors (withoutVertices G Z))
    (List.finRange n) starts
  !(visited.any Y)

theorem intercepts_eq_true_iff (G : DAG n) (X Y Z : Vertices n) (disjoint : Disjoint X Y) :
    intercepts? G X Y Z = true ↔ Intercepts G X Y Z := by
  simp only [intercepts?, Bool.not_eq_true', List.any_eq_false, Intercepts]
  constructor
  · intro stopped x y inX inY walk
    have outX : Z x = false := by
      clear inY
      induction walk with
      | single _ head _ => exact head
      | extend _ _ _ ih => exact ih
    have visited : y ∈ MixedGraph.exploreStack (directedSuccessors (withoutVertices G Z))
        (List.finRange n) ((List.finRange n).filter fun v => X v && !Z v) :=
      (MixedGraph.mem_exploreStack_iff List.mem_finRange).mpr
        ⟨x, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [inX, outX]⟩,
          directed_walk_iff_reach.mpr (.inr ((deleted_graph_iff_avoiding_walk _ _ _ _).mpr walk))⟩
    simpa [inY] using stopped y visited
  · intro intercepts y visited
    obtain ⟨x, start, reached⟩ := (MixedGraph.mem_exploreStack_iff List.mem_finRange).mp visited
    have inX := (Bool.and_eq_true_iff.mp (List.mem_filter.mp start).2).1
    rcases directed_walk_iff_reach.mp reached with rfl | walk
    · simp [disjoint x inX]
    · cases inY : Y y with
      | false => simp
      | true => exact (intercepts x y inX inY ((deleted_graph_iff_avoiding_walk _ _ _ _).mp walk)).elim

def included? (A B : Vertices n) : Bool :=
  (List.finRange n).all fun v => !A v || B v

private theorem included_eq_true_iff (A B : Vertices n) : included? A B = true ↔ Included A B := by
  simp [included?, Included, List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro implication v inside
    simpa [inside] using implication v
  · intro implication v
    cases active : A v with
    | false => exact .inl rfl
    | true => exact .inr (implication v active)

/-- Compute the greatest constrained front-door set if a witness exists. -/
def findFrontdoorSet (G : DAG n) (X Y I R : Vertices n) : Option (Vertices n) :=
  let candidates := greatestCandidates G X Y R
  if included? I candidates && intercepts? G X Y candidates then some candidates else none

/-- A successful output satisfies all three conditions and contains every
other front-door set obeying the same constraints. -/
theorem find_frontdoor_set_correct {G : DAG n} {X Y I R Z : Vertices n}
    (disjoint : Disjoint X Y) :
    findFrontdoorSet G X Y I R = some Z ↔
      IsFrontdoorSet G X Y I R Z ∧
        ∀ W, IsFrontdoorSet G X Y I R W → Included W Z := by
  have admissible := greatest_candidates_eligible G X Y R
  have covers (W : Vertices n) (valid : IsFrontdoorSet G X Y I R W) :
      Included W (greatestCandidates G X Y R) :=
    eligible_included_in_greatest valid.2.1
  have tests : (included? I (greatestCandidates G X Y R) &&
      intercepts? G X Y (greatestCandidates G X Y R)) = true ↔
      IsFrontdoorSet G X Y I R (greatestCandidates G X Y R) := by
    simp [included_eq_true_iff, intercepts_eq_true_iff G X Y _ disjoint,
      IsFrontdoorSet, admissible]
  simp only [findFrontdoorSet, Bool.and_eq_true] at ⊢
  split
  · rename_i passed
    have valid := tests.mp (Bool.and_eq_true_iff.mpr passed)
    constructor
    · intro equality
      have same := Option.some.inj equality
      subst Z
      exact ⟨valid, covers⟩
    · rintro ⟨validZ, greatestZ⟩
      apply congrArg some
      funext v
      have both := covers Z validZ v
      have other := greatestZ _ valid v
      cases hv : Z v <;> cases hw : greatestCandidates G X Y R v <;> simp_all
  · rename_i failed
    constructor
    · intro equality
      cases equality
    · rintro ⟨validZ, _⟩
      have coversZ := covers Z validZ
      have valid : IsFrontdoorSet G X Y I R (greatestCandidates G X Y R) :=
        ⟨fun v inside => coversZ v (validZ.1 v inside), admissible, intercepts_mono coversZ validZ.2.2⟩
      exact (failed (Bool.and_eq_true_iff.mp (tests.mpr valid))).elim

/-- The negative result excludes every constrained front-door witness. -/
theorem find_frontdoor_set_eq_none_iff {G : DAG n} {X Y I R : Vertices n}
    (disjoint : Disjoint X Y) :
    findFrontdoorSet G X Y I R = none ↔ ¬ ∃ Z, IsFrontdoorSet G X Y I R Z := by
  constructor
  · rintro noneFound ⟨Z, validZ⟩
    have covers := eligible_included_in_greatest validZ.2.1
    have greatest : IsFrontdoorSet G X Y I R (greatestCandidates G X Y R) :=
      ⟨fun v inside => covers v (validZ.1 v inside), greatest_candidates_eligible G X Y R,
        intercepts_mono covers validZ.2.2⟩
    have found := (find_frontdoor_set_correct disjoint).mpr
      ⟨greatest, fun _ valid => eligible_included_in_greatest valid.2.1⟩
    rw [noneFound] at found
    cases found
  · intro impossible
    cases found : findFrontdoorSet G X Y I R with
    | none => rfl
    | some Z => exact (impossible ⟨Z, ((find_frontdoor_set_correct disjoint).mp found).1⟩).elim

end

end OpenCausalScience.Papers.WienobstEtAl2024.FrontdoorSearch
