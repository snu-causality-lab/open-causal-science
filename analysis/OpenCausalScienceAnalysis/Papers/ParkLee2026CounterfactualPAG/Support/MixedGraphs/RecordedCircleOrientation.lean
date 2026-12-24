import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedHeadBalance

namespace CtfLean.RecordedCircleOrientation

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkEquivalence CircleComponentOrientation
open OrientationRuleRun OrientationRuleSaturation RecordedCircleCompletion RecordedHeadBalance

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem flip_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem head_adj {g : Diagram V} {x y : V} (head : HeadInto g x y) : GraphAdj g x y :=
  head.elim Or.inl (fun pair => .inr (.inr pair))

private theorem circle_head {x y : V} (head : HeadInto (recordedCircleSubdiagram base marks) x y) :
    HeadInto base x y ∧ BothCircles marks x y := by
  rcases head with arrow | pair | pair
  · exact ⟨.inl arrow.1,arrow.2⟩
  · exact ⟨.inr (.inl pair.1),pair.2⟩
  · exact ⟨.inr (.inr pair.1),⟨pair.2.2,pair.2.1⟩⟩

private theorem chord_stays_double_circle (mag : BaseMAG base) (run : OrientationRun base marks)
    (balance : RecordedHeadBalance base marks) {x y z : V}
    (left : GraphAdj (recordedCircleSubdiagram base marks) x y)
    (right : GraphAdj (recordedCircleSubdiagram base marks) y z) (chord : GraphAdj base x z) :
    GraphAdj (recordedCircleSubdiagram base marks) x z := by
  have distinct {a b : V} (edge : GraphAdj base a b) : a ≠ b := by
    intro same
    subst b
    rcases edge with direct | reverse | pair
    · exact mag.acyclic _ _ direct (.refl _)
    · exact mag.acyclic _ _ reverse (.refl _)
    · exact (mag.ancestral _ _ pair).1 (.refl _)
  obtain ⟨leftBase,leftMarks⟩ := (recorded_circle_skeleton x y).mp left
  obtain ⟨rightBase,rightMarks⟩ := (recorded_circle_skeleton y z).mp right
  have leftCircle := (pair_of_circles_iff run x y).mp leftMarks
  have rightCircle := (pair_of_circles_iff run y z).mp rightMarks
  exact (recorded_circle_skeleton x z).mpr
    ⟨chord, fun forward => leftMarks.1 (balance x z y (distinct leftBase)
      forward (flip_adj rightBase) rightCircle.1), fun reverse => rightMarks.2
      (balance z x y (distinct rightBase).symm reverse leftBase leftCircle.2)⟩

/-- The recorded double-circle graph contains no unshielded collider,
including when a collider's chord is present only in the base skeleton. -/
theorem recorded_circle_subdiagram_collider_free (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (sat : Saturated base marks) :
    ∀ x y z, ¬ UnshieldedCollider (recordedCircleSubdiagram base marks) x y z := by
  have balance := saturated_recorded_head_balance mag finite run sat
  have sound := orientation_run_marks_sound mag run
  intro x y z collider
  have fromX := circle_head collider.2.2.1
  have fromZ := circle_head collider.2.2.2
  by_cases chord : GraphAdj base x z
  · exact collider.2.1 (chord_stays_double_circle mag run balance
      (head_adj collider.2.2.1) (flip_adj (head_adj collider.2.2.2)) chord)
  · exact fromX.2.1 (sound.2.2 _ _ ⟨z,collider.1,chord,fromX.1,fromZ.1⟩)

theorem recorded_circle_has_collider_free_DAG_orientation (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (sat : Saturated base marks) :
    ∃ circles : Diagram V, BaseMAG circles ∧ (∀ x y, ¬ circles.bidirected x y) ∧
      (∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj circles x y) ∧
      Subrel (recordedCircleSubdiagram base marks).directed circles.directed ∧
      (∀ x y z, ¬ UnshieldedCollider circles x y z) := by
  let graph := recordedCircleSubdiagram base marks
  have heads : Subrel graph.directed base.directed := fun {_ _} edge => edge.1
  have acyclic : Acyclic graph := by
    intro a b forward returns
    exact mag.acyclic _ _ forward.1 (ancestor_mono heads returns)
  have ancestry (a b : V) (pair : Spouses graph a b) :
      ¬ Ancestor graph.directed a b ∧ ¬ Ancestor graph.directed b a := by
    have old := mag.ancestral _ _ (pair.imp And.left And.left)
    exact ⟨fun p => old.1 (ancestor_mono heads p),fun p => old.2 (ancestor_mono heads p)⟩
  exact collider_free_DAG_extension finite graph acyclic ancestry
    (recorded_circle_subdiagram_collider_free mag finite run sat)

#print axioms recorded_circle_has_collider_free_DAG_orientation

end CtfLean.RecordedCircleOrientation
