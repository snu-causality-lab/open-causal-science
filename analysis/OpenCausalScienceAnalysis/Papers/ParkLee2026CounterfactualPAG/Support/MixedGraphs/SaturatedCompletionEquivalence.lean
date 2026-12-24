import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SaturatedMarkDiscrimination
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ClosestPathActivation

/-! A maximal ancestral completion of the saturated marks is equivalent
once it preserves the skeleton and the unshielded colliders. No separate
agreement assumption about the higher-order discriminating paths is needed. -/

namespace CtfLean.SaturatedCompletionEquivalence

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open OrientationRuleRun OrientationRuleSaturation LoyalMAGCompletion
open SaturatedDiscriminatingPaths SaturatedMarkDiscrimination
open ClosestActivePaths MinimalPathOrdered OrderedActivePathTransfer ClosestPathActivation

variable {V : Type} {base candidate : Diagram V} {marks : Marks V}

private theorem reverse_status {p c t : V}
    (status : TripleCollider base p c t ↔ TripleCollider candidate p c t) :
    TripleCollider base t c p ↔ TripleCollider candidate t c p :=
  and_comm.trans (status.trans and_comm)

theorem marked_completion_agrees_on_orders (mag : BaseMAG base) (other : BaseMAG candidate)
    (run : OrientationRun base marks) (saturated : Saturated base marks)
    (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj candidate x y)
    (unshielded : ∀ x y z, UnshieldedCollider base x y z ↔ UnshieldedCollider candidate x y z)
    (respects : RespectsMarks marks candidate) (n : Nat) (x y z : V) :
    (OrderedAtMost base n x y z →
      OrderedAtMost candidate n x y z ∧ (TripleCollider base x y z ↔ TripleCollider candidate x y z)) ∧
    (OrderedAtMost candidate n x y z →
      OrderedAtMost base n x y z ∧ (TripleCollider base x y z ↔ TripleCollider candidate x y z)) := by
  induction n generalizing x y z with
  | zero =>
    have statuses (different : x ≠ z) (absent : ¬ GraphAdj base x z) :
        TripleCollider base x y z ↔ TripleCollider candidate x y z := by
      have notThere : ¬ GraphAdj candidate x z := fun edge => absent ((skeleton x z).mpr edge)
      exact ⟨fun baseCollider => ((unshielded x y z).mp ⟨different, absent, baseCollider⟩).2.2,
        fun candidateCollider => ((unshielded x y z).mpr ⟨different, notThere, candidateCollider⟩).2.2⟩
    constructor
    · rintro ⟨left, right, different, absent⟩
      exact ⟨⟨(skeleton x y).mp left, (skeleton y z).mp right, different,
        fun edge => absent ((skeleton x z).mpr edge)⟩, statuses different absent⟩
    · rintro ⟨left, right, different, absent⟩
      have notHere : ¬ GraphAdj base x z := fun edge => absent ((skeleton x z).mp edge)
      exact ⟨⟨(skeleton x y).mpr left, (skeleton y z).mpr right, different, notHere⟩,
        statuses different notHere⟩
  | succ n ih =>
    have reads {s c : V} {inside : List V}
        (prior : Triples (fun a b d => OrderedAtMost base n a b d ∧ TripleCollider base a b d)
          s inside c) : Triples (RecordedCollider marks) s inside c :=
      Triples.imp (fun a b d proof => saturated_records_all_ordered_colliders mag run saturated
        ⟨proof.2, n, proof.1⟩ :
        ∀ a b d, OrderedAtMost base n a b d ∧ TripleCollider base a b d →
          RecordedCollider marks a b d) prior
    constructor
    · rintro (earlier | ⟨s,p,t,previous,position,path,prior⟩)
      · have lower := (ih x y z).1 earlier
        exact ⟨.inl lower.1, lower.2⟩
      · have moved := discriminating_paths_of_saturated_marks mag other run saturated skeleton respects
          (.inl path) (reads prior)
        have movedPrior := Triples.imp (fun a b d clause =>
          let trans := (ih a b d).1 clause.1
          ⟨trans.1, trans.2.mp clause.2⟩ :
          ∀ a b d, OrderedAtMost base n a b d ∧ TripleCollider base a b d →
            OrderedAtMost candidate n a b d ∧ TripleCollider candidate a b d) prior
        refine ⟨.inr ⟨s,p,t,previous,position,moved.2.1,movedPrior⟩, ?_⟩
        rcases position with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact moved.2.2
        · exact reverse_status moved.2.2
    · rintro (earlier | ⟨s,p,t,previous,position,path,prior⟩)
      · have lower := (ih x y z).2 earlier
        exact ⟨.inl lower.1, lower.2⟩
      · have movedPrior := Triples.imp (fun a b d clause =>
          let trans := (ih a b d).2 clause.1
          ⟨trans.1, trans.2.mpr clause.2⟩ :
          ∀ a b d, OrderedAtMost candidate n a b d ∧ TripleCollider candidate a b d →
            OrderedAtMost base n a b d ∧ TripleCollider base a b d) prior
        have moved := discriminating_paths_of_saturated_marks mag other run saturated skeleton respects
          (.inr path) (reads movedPrior)
        refine ⟨.inr ⟨s,p,t,previous,position,moved.1,movedPrior⟩, ?_⟩
        rcases position with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact moved.2.2
        · exact reverse_status moved.2.2

theorem saturated_mark_completion_markov_equivalent (mag : BaseMAG base) (other : BaseMAG candidate)
    (run : OrientationRun base marks) (saturated : Saturated base marks)
    (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj candidate x y)
    (unshielded : ∀ x y z, UnshieldedCollider base x y z ↔ UnshieldedCollider candidate x y z)
    (respects : RespectsMarks marks candidate) : MarkovEquivalent base candidate := by
  have same := marked_completion_agrees_on_orders mag other run saturated skeleton unshielded respects
  have transfer {g h : Diagram V} (first : BaseMAG g) (second : BaseMAG h)
      (adjacent : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
      (sameUnshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
      (ordered : ∀ n x y z, OrderedAtMost g n x y z → (TripleCollider g x y z ↔ TripleCollider h x y z))
      (s t : V) (condition : V → Prop) (connection : MConnected g condition s t) :
      MConnected h condition s t := by
    obtain ⟨i,j,inside,cost,closest⟩ := closest_active_exists connection
    have triples := minimal_active_path_triples_have_order first closest.minimal
    have opens := closest_path_colliders_have_ordered_activation g first condition s i t j inside cost closest
    obtain ⟨newI,newJ,path⟩ := ordered_active_walk_transport first second adjacent sameUnshielded
      ordered closest.path.active triples opens
    exact ⟨newI,newJ,inside,path,closest.simple⟩
  intro s t condition _ _ _
  exact ⟨transfer mag other skeleton unshielded
      (fun n x y z ordered => ((same n x y z).1 ordered).2) s t condition,
    transfer other mag (fun x y => (skeleton x y).symm) (fun x y z => (unshielded x y z).symm)
      (fun n x y z ordered => ((same n x y z).2 ordered).2.symm) s t condition⟩

/-- A purely graphical extension condition. It carries no assumption
that the supplied MAG completions are already Markov equivalent. -/
def CircleTailExtensions (base : Diagram V) (marks : Marks V) : Prop :=
  ∀ x y, GraphAdj base x y → marks.circleAt x y →
    ∃ completion, BaseMAG completion ∧
      (∀ a b, GraphAdj base a b ↔ GraphAdj completion a b) ∧
      (∀ a b c, UnshieldedCollider base a b c ↔ UnshieldedCollider completion a b c) ∧
      RespectsMarks marks completion ∧ completion.directed y x

theorem exhausted_arrowhead_complete_of_circle_tail_extensions (mag : BaseMAG base)
    (extendsCircles : ∀ marks, OrientationRun base marks → Saturated base marks → CircleTailExtensions base marks) :
    ExhaustedArrowheadComplete base := by
  intro final run saturated x y invariant
  apply Classical.byContradiction
  intro notRecorded
  have reflexive : MarkovEquivalent base base := fun _ _ _ _ _ _ => Iff.rfl
  have initialHead := invariant base mag reflexive
  have sound := orientation_run_respects_marks mag run
  have noArrow : ¬ final.arrows y x := fun arrow =>
    actual_arrow_excludes_head mag (sound.arrows _ _ arrow) initialHead
  have adjacent : GraphAdj base x y := initialHead.elim Or.inl (fun pair => .inr (.inr pair))
  obtain ⟨completion, other, skeleton, unshielded, respects, reversed⟩ :=
    extendsCircles final run saturated x y adjacent ⟨notRecorded,noArrow⟩
  have same := saturated_mark_completion_markov_equivalent mag other run saturated skeleton unshielded respects
  exact actual_arrow_excludes_head other reversed (invariant completion other same)

#print axioms marked_completion_agrees_on_orders
#print axioms saturated_mark_completion_markov_equivalent
#print axioms exhausted_arrowhead_complete_of_circle_tail_extensions

end CtfLean.SaturatedCompletionEquivalence
