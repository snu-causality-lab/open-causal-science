import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedCompletionPaths

/-! Parent runs and shortest ancestry in the recorded head augmentation. -/

namespace CtfLean.RecordedAugmentationRoutes

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence ShortestDirectedRoutes
open OrientationRuleRun OrientationRuleSaturation SaturatedMarkDiscrimination
open RecordedCircleCompletion RecordedHeadBalance RecordedCompletionAncestry RecordedCompletionPaths
open RecordedBalanceSpineAdjacency RecordedBalanceR4Target

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem flip_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

theorem augmented_arrow_heads {x y : V} (arrow : (recordedHeadAugment base marks).directed x y) :
    marks.heads x y ∧ ¬ marks.heads y x :=
  arrow.2.elim id (fun circle => circle.2.elim)

theorem augmented_pair_heads {x y : V} (pair : Spouses (recordedHeadAugment base marks) x y) :
    marks.heads x y ∧ marks.heads y x :=
  pair.elim And.right (fun p => ⟨p.2.2,p.2.1⟩)

theorem recorded_head_in_augmentation (mag : BaseMAG base) (run : OrientationRun base marks)
    {x y : V} (head : marks.heads x y) : HeadInto (recordedHeadAugment base marks) x y :=
  (complete_recorded_respects_marks mag run).heads _ _ head

theorem augmentation_adjacency_in_base {x y : V} (has : GraphAdj (recordedHeadAugment base marks) x y) :
    GraphAdj base x y := by
  rcases has with direct | reverse | pair
  · exact direct.1
  · exact flip_adj reverse.1
  · exact pair.elim And.left (fun reversed => flip_adj reversed.1)

theorem augmented_pair_is_base_pair (mag : BaseMAG base) (run : OrientationRun base marks)
    {x y : V} (pair : Spouses (recordedHeadAugment base marks) x y) : Spouses base x y := by
  obtain ⟨xy,yx⟩ := augmented_pair_heads pair
  have old := orientation_run_respects_marks mag run
  rcases old.heads _ _ xy with direct | spouse
  · exact (actual_arrow_excludes_head mag direct (old.heads _ _ yx)).elim
  · exact spouse

theorem augmented_acyclic_ancestral (mag : BaseMAG base) (finite : FiniteExogenous.Enumerated V)
    (run : OrientationRun base marks) (sat : Saturated base marks) :
    Acyclic (recordedHeadAugment base marks) ∧
      ∀ x y, Spouses (recordedHeadAugment base marks) x y →
        ¬ Ancestor (recordedHeadAugment base marks).directed x y ∧
        ¬ Ancestor (recordedHeadAugment base marks).directed y x := by
  obtain ⟨circle, dag, pure, skeleton, _, _⟩ :=
    RecordedCircleOrientation.recorded_circle_has_collider_free_DAG_orientation mag finite run sat
  obtain ⟨acyclic,ancestral⟩ := recorded_completion_acyclic_ancestral mag finite run sat
    (fun _ _ a => dag.acyclic _ _ a) pure skeleton
  have sub : Subrel (recordedHeadAugment base marks).directed (completeRecorded base marks circle).directed :=
    fun {_ _} a => ⟨a.1,.inl (augmented_arrow_heads a)⟩
  constructor
  · intro a b arrow returns
    exact acyclic (sub arrow) (ancestor_mono sub returns)
  · intro a b pair
    exact ⟨fun path => (ancestral a b pair).1 (ancestor_mono sub path),
      fun path => (ancestral a b pair).2 (ancestor_mono sub path)⟩

/-- A shortest augmented ancestry route uses recorded tails after the first edge. -/
theorem augmented_shortest_suffix_recorded (balance : RecordedHeadBalance base marks)
    (run : OrientationRun base marks)
    (acyclic : Acyclic (recordedHeadAugment base marks))
    (ancestral : ∀ x y, Spouses (recordedHeadAugment base marks) x y →
      ¬ Ancestor (recordedHeadAugment base marks).directed x y ∧
      ¬ Ancestor (recordedHeadAugment base marks).directed y x)
    (mag : BaseMAG base) {x y t : V} {within : V → Prop} {rest : List V}
    (shortest : ShortestTo (recordedHeadAugment base marks) within x (y :: rest) t)
    (first : (recordedHeadAugment base marks).directed x y)
    (tail : DirectedRoute (recordedHeadAugment base marks).directed y rest t) :
    DirectedRoute marks.arrows y rest t := by
  induction tail generalizing x with
  | here y => exact .here y
  | @step y z after t second later ih =>
    have fixed : marks.arrows y z := by
      apply Classical.byContradiction
      intro circle
      have xz : x ≠ z := by
        intro eq
        subst z
        exact acyclic first (.tail (.refl _) second)
      have head := balance x y z xz (augmented_arrow_heads first).1 second.1
        ⟨(augmented_arrow_heads second).2,circle⟩
      have skip : (recordedHeadAugment base marks).directed x z := by
        rcases recorded_head_in_augmentation mag run head with arrow | pair
        · exact arrow
        · exact ((ancestral _ _ pair).1 (.tail (.tail (.refl _) first) second)).elim
      have shorter := shortest.minimum (z :: after) t (.step skip later) shortest.target
      simp only [List.length_cons] at shorter
      omega
    refine .step fixed (ih ?_ second)
    refine ⟨.step second later,shortest.target,?_⟩
    intro other last route target
    exact Nat.le_of_succ_le_succ (shortest.minimum (y :: other) last (.step first route) target)

theorem recorded_route_in_base (mag : BaseMAG base) (run : OrientationRun base marks)
    {x t : V} {after : List V} (route : DirectedRoute marks.arrows x after t) :
    DirectedRoute base.directed x after t := by
  have sound := orientation_run_respects_marks mag run
  induction route with
  | here => exact .here _
  | step fixed _ ih => exact .step (sound.arrows _ _ fixed) ih

inductive RecordedParentSpouseRun (base : Diagram V) (marks : Marks V) (target : V) :
    V → List V → V → Prop
  | edge : Spouses (recordedHeadAugment base marks) x y → RecordedParentSpouseRun base marks target x [] y
  | prepend : Spouses (recordedHeadAugment base marks) x y → marks.arrows y target →
      RecordedParentSpouseRun base marks target y rest z → RecordedParentSpouseRun base marks target x (y :: rest) z

private theorem parent_spouse_run_split {s p c t : V} {prior : List V}
    (run : RecordedParentSpouseRun base marks t s (prior ++ [p]) c) :
    ColliderParentPrefix marks t s prior p ∧ marks.arrows p t ∧ marks.heads c p := by
  induction prior generalizing s with
  | nil =>
    cases run with
    | prepend first parent chain =>
      cases chain with
      | edge second => exact ⟨.edge (augmented_pair_heads first).1,parent,(augmented_pair_heads second).2⟩
  | cons q rest ih =>
    cases run with
    | prepend first parent chain =>
      obtain ⟨earlier,last,incoming⟩ := ih chain
      have neighbor : marks.heads (rest.headD p) q := by
        cases rest with
        | nil =>
          cases chain with
          | prepend pair _ _ => exact (augmented_pair_heads pair).2
        | cons _ _ =>
          cases chain with
          | prepend pair _ _ => exact (augmented_pair_heads pair).2
      exact ⟨.prepend (augmented_pair_heads first).1 parent neighbor earlier,last,incoming⟩

theorem recorded_parent_spouse_run_forbids_terminal_circle (sat : Saturated base marks)
    {s p c t : V} {prior : List V} (run : RecordedParentSpouseRun base marks t s (prior ++ [p]) c)
    (simple : (s :: (prior ++ [p,c,t])).Nodup) (unshielded : ¬ GraphAdj base s t)
    (last : (recordedHeadAugment base marks).directed c t) (variableTail : ¬ marks.arrows c t) : False := by
  obtain ⟨earlier,parent,incoming⟩ := parent_spouse_run_split run
  have antecedent : DiscriminatingAntecedent base marks s p c t prior :=
    ⟨earlier,parent,incoming,last.1,simple,unshielded⟩
  have circle : marks.circleAt t c := ⟨(augmented_arrow_heads last).2,variableTail⟩
  by_cases collider : TripleCollider base p c t
  · exact sat _ _ (.r4Collider antecedent circle collider)
  · exact sat _ _ (.r4Noncollider antecedent circle collider)

#print axioms augmented_shortest_suffix_recorded
#print axioms recorded_parent_spouse_run_forbids_terminal_circle

end CtfLean.RecordedAugmentationRoutes
