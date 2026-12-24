import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SaturatedCompletionEquivalence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CircleComponentOrientation

/-! Graph completion using the actual marks recorded by R0–R4. -/

namespace CtfLean.RecordedCircleCompletion

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkEquivalence CircleComponentOrientation
open OrientationRuleRun OrientationRuleSaturation SaturatedMarkDiscrimination SaturatedCompletionEquivalence

variable {V : Type} {base circles : Diagram V} {marks : Marks V}

private theorem swap_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem head_adj {g : Diagram V} {x y : V} (head : HeadInto g x y) : GraphAdj g x y :=
  head.elim Or.inl (fun pair => .inr (.inr pair))

theorem recorded_arrow_has_head (run : OrientationRun base marks) {x y : V}
    (arrow : marks.arrows x y) : marks.heads x y := by
  induction run with
  | start => exact arrow.elim
  | step _ move ih =>
    rcases arrow with old | wrote
    · exact .inl (ih old)
    · cases move <;> first | exact .inr wrote | exact (List.not_mem_nil wrote).elim

def BothCircles (marks : Marks V) (x y : V) : Prop :=
  ¬ marks.heads x y ∧ ¬ marks.heads y x

theorem pair_of_circles_iff (run : OrientationRun base marks) (x y : V) :
    BothCircles marks x y ↔ marks.circleAt x y ∧ marks.circleAt y x :=
  ⟨fun h => ⟨⟨h.1, fun a => h.2 (recorded_arrow_has_head run a)⟩,
    ⟨h.2, fun a => h.1 (recorded_arrow_has_head run a)⟩⟩, fun h => ⟨h.1.1,h.2.1⟩⟩

def recordedCircleSubdiagram (base : Diagram V) (marks : Marks V) : Diagram V :=
  ⟨fun x y => base.directed x y ∧ BothCircles marks x y,
    fun x y => base.bidirected x y ∧ BothCircles marks x y⟩

theorem recorded_circle_skeleton (x y : V) : GraphAdj (recordedCircleSubdiagram base marks) x y ↔
    GraphAdj base x y ∧ BothCircles marks x y := by
  constructor
  · rintro (ab | ba | ab | ba)
    · exact ⟨.inl ab.1, ab.2⟩
    · exact ⟨.inr (.inl ba.1), ⟨ba.2.2,ba.2.1⟩⟩
    · exact ⟨.inr (.inr (.inl ab.1)), ab.2⟩
    · exact ⟨.inr (.inr (.inr ba.1)), ⟨ba.2.2,ba.2.1⟩⟩
  · rintro ⟨ab | ba | ab | ba, h⟩
    · exact .inl ⟨ab,h⟩
    · exact .inr (.inl ⟨ba,⟨h.2,h.1⟩⟩)
    · exact .inr (.inr (.inl ⟨ab,h⟩))
    · exact .inr (.inr (.inr ⟨ba,⟨h.2,h.1⟩⟩))

def completeRecorded (base : Diagram V) (marks : Marks V) (circles : Diagram V) : Diagram V :=
  ⟨fun x y => GraphAdj base x y ∧ ((marks.heads x y ∧ ¬ marks.heads y x) ∨
      (BothCircles marks x y ∧ circles.directed x y)),
    fun x y => GraphAdj base x y ∧ marks.heads x y ∧ marks.heads y x⟩

private theorem keeps_head {x y : V} (adj : GraphAdj base x y) (head : marks.heads x y) :
    HeadInto (completeRecorded base marks circles) x y := by
  by_cases back : marks.heads y x
  · exact .inr (.inl ⟨adj,head,back⟩)
  · exact .inl ⟨adj,.inl ⟨head,back⟩⟩

private theorem head_recorded_or_circle {x y : V} (head : HeadInto (completeRecorded base marks circles) x y) :
    marks.heads x y ∨ (BothCircles marks x y ∧ circles.directed x y) := by
  rcases head with direct | ab | ba
  · exact direct.2.elim (fun heads => .inl heads.1) Or.inr
  · exact .inl ab.2.1
  · exact .inl ba.2.2

theorem complete_recorded_respects_marks (mag : BaseMAG base) (run : OrientationRun base marks) :
    RespectsMarks marks (completeRecorded base marks circles) := by
  have old := orientation_run_respects_marks mag run
  refine ⟨fun x y head => keeps_head (head_adj (old.heads _ _ head)) head, ?_⟩
  intro x y arrow
  exact ⟨.inl (old.arrows _ _ arrow), .inl ⟨recorded_arrow_has_head run arrow,
    fun head => actual_arrow_excludes_head mag (old.arrows _ _ arrow) (old.heads _ _ head)⟩⟩

theorem complete_recorded_skeleton (pure : ∀ x y, ¬ circles.bidirected x y)
    (sameCircles : ∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj circles x y) :
    ∀ x y, GraphAdj base x y ↔ GraphAdj (completeRecorded base marks circles) x y := by
  intro x y
  constructor
  · intro edge
    by_cases intoY : marks.heads x y
    · exact head_adj (keeps_head edge intoY)
    · by_cases intoX : marks.heads y x
      · exact swap_adj (head_adj (keeps_head (swap_adj edge) intoX))
      · have c := (sameCircles x y).mp ((recorded_circle_skeleton x y).mpr ⟨edge, intoY, intoX⟩)
        rcases c with ab | ba | ab | ba
        · exact .inl ⟨edge, .inr ⟨⟨intoY,intoX⟩,ab⟩⟩
        · exact .inr (.inl ⟨swap_adj edge, .inr ⟨⟨intoX,intoY⟩,ba⟩⟩)
        · exact (pure _ _ ab).elim
        · exact (pure _ _ ba).elim
  · rintro (ab | ba | ab | ba)
    · exact ab.1
    · exact swap_adj ba.1
    · exact ab.1
    · exact swap_adj ba.1

/-- The syntactic CP1 implication for recorded heads. -/
def RecordedHeadBalance (base : Diagram V) (marks : Marks V) : Prop :=
  ∀ x y z, x ≠ z → marks.heads x y → GraphAdj base y z → marks.circleAt z y → marks.heads x z

/-- The first part of CP1 follows immediately from exhaustion of R1. -/
theorem recorded_head_then_circle_shields (saturated : Saturated base marks) {x y z : V}
    (different : x ≠ z) (head : marks.heads x y) (edge : GraphAdj base y z)
    (atY : marks.circleAt z y) : GraphAdj base x z := by
  apply Classical.byContradiction
  intro absent
  exact saturated _ _ (.r1 head edge different absent atY)

/-- A failure of the recorded CP1 implication leaves an actual circle on the chord. -/
theorem no_propagated_head_gives_circle (saturated : Saturated base marks) {x y z : V}
    (head : marks.heads x y) (atY : marks.circleAt z y) (edge : GraphAdj base y z)
    (missing : ¬ marks.heads x z) : marks.circleAt x z :=
  ⟨missing, fun arrow => saturated _ _ (.r2TailHead arrow head (swap_adj edge) atY)⟩


theorem complete_recorded_same_unshielded (mag : BaseMAG base) (run : OrientationRun base marks)
    (saturated : Saturated base marks) (pure : ∀ x y, ¬ circles.bidirected x y)
    (sameCircles : ∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj circles x y)
    (circleColliders : ∀ x y z, ¬ UnshieldedCollider circles x y z) :
    ∀ x y z, UnshieldedCollider base x y z ↔
      UnshieldedCollider (completeRecorded base marks circles) x y z := by
  have skeleton := complete_recorded_skeleton pure sameCircles
  have old := orientation_run_respects_marks mag run
  have keeps := complete_recorded_respects_marks (circles := circles) mag run
  have sound := orientation_run_marks_sound mag run
  intro x y z
  constructor
  · intro collider
    have reversed : UnshieldedCollider base z y x :=
      ⟨collider.1.symm, fun a => collider.2.1 (swap_adj a), collider.2.2.2, collider.2.2.1⟩
    exact ⟨collider.1, fun e => collider.2.1 ((skeleton x z).mpr e),
      keeps.heads _ _ (sound.2.2 _ _ ⟨z,collider⟩),
      keeps.heads _ _ (sound.2.2 _ _ ⟨x,reversed⟩)⟩
  · intro collider
    have noChord : ¬ GraphAdj base x z := fun e => collider.2.1 ((skeleton x z).mp e)
    rcases head_recorded_or_circle collider.2.2.1 with fromX | ⟨xc, xDir⟩
    · rcases head_recorded_or_circle collider.2.2.2 with fromZ | ⟨zc, _⟩
      · exact ⟨collider.1, noChord, old.heads _ _ fromX, old.heads _ _ fromZ⟩
      · have edgeZY := (skeleton z y).mpr (head_adj collider.2.2.2)
        exact (noChord (recorded_head_then_circle_shields saturated collider.1 fromX
          (swap_adj edgeZY) ((pair_of_circles_iff run z y).mp zc).1)).elim
    · rcases head_recorded_or_circle collider.2.2.2 with fromZ | ⟨_, zDir⟩
      · have edgeXY := (skeleton x y).mpr (head_adj collider.2.2.1)
        exact (noChord (swap_adj (recorded_head_then_circle_shields saturated collider.1.symm fromZ
          (swap_adj edgeXY) ((pair_of_circles_iff run x y).mp xc).1))).elim
      · apply False.elim
        exact circleColliders x y z ⟨collider.1,
          fun e => noChord ((recorded_circle_skeleton x z).mp ((sameCircles x z).mpr e)).1,
          .inl xDir, .inl zDir⟩

theorem complete_recorded_reflects_headed_circle {x y : V}
    (edge : GraphAdj base x y) (circle : marks.circleAt x y) (intoX : marks.heads y x) :
    (completeRecorded base marks circles).directed y x :=
  ⟨swap_adj edge, .inl ⟨intoX,circle.1⟩⟩

theorem complete_recorded_reflects_circle_edge {x y : V}
    (edge : GraphAdj base x y) (both : BothCircles marks x y) (direction : circles.directed y x) :
    (completeRecorded base marks circles).directed y x :=
  ⟨swap_adj edge, .inr ⟨⟨both.2,both.1⟩,direction⟩⟩

/-- The construction realizes every headed circle as a tail, provided
the assembled complete diagram is ancestral and maximal. -/
theorem completed_headed_circles_are_not_invariant (mag : BaseMAG base)
    (run : OrientationRun base marks) (saturated : Saturated base marks)
    (pure : ∀ x y, ¬ circles.bidirected x y)
    (sameCircles : ∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj circles x y)
    (circleColliders : ∀ x y z, ¬ UnshieldedCollider circles x y z)
    (other : BaseMAG (completeRecorded base marks circles)) {x y : V}
    (circle : marks.circleAt x y) (intoX : marks.heads y x) :
    ¬ LoyalMAGCompletion.InvariantHead base x y := by
  have equivalent := saturated_mark_completion_markov_equivalent mag other run saturated
    (complete_recorded_skeleton pure sameCircles)
    (complete_recorded_same_unshielded mag run saturated pure sameCircles circleColliders)
    (complete_recorded_respects_marks mag run)
  have edge := swap_adj (head_adj ((orientation_run_respects_marks mag run).heads _ _ intoX))
  exact fun h => actual_arrow_excludes_head other
    (complete_recorded_reflects_headed_circle edge circle intoX) (h _ other equivalent)

#print axioms complete_recorded_same_unshielded
#print axioms completed_headed_circles_are_not_invariant

end CtfLean.RecordedCircleCompletion
