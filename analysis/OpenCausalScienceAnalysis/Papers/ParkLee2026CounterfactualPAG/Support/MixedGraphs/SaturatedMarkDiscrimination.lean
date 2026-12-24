import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SaturatedDiscriminatingPaths

/-! The discriminating paths supported by a saturated run have the
same terminal status in every MAG respecting its marks and skeleton. -/

namespace CtfLean.SaturatedMarkDiscrimination

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer
open OrientationRuleRun OrientationRuleSaturation SaturatedDiscriminatingPaths

variable {V : Type} {base candidate : Diagram V} {marks : Marks V}

structure RespectsMarks (marks : Marks V) (candidate : Diagram V) : Prop where
  heads : ∀ x y, marks.heads x y → HeadInto candidate x y
  arrows : ∀ x y, marks.arrows x y → candidate.directed x y

theorem orientation_run_respects_marks (mag : BaseMAG base) (run : OrientationRun base marks) :
    RespectsMarks marks base := by
  have sound := orientation_run_marks_sound mag run
  have reflexive : MarkovEquivalent base base := fun _ _ _ _ _ _ => Iff.rfl
  exact ⟨fun x y record => sound.1 x y record base mag reflexive,
    fun x y record => sound.2.1 x y record base mag reflexive⟩

theorem actual_arrow_excludes_head {g : Diagram V} (mag : BaseMAG g) {x y : V} (arrow : g.directed x y) :
    ¬ HeadInto g y x := by
  rintro (reverse | paired)
  · exact mag.acyclic x y arrow (.tail (.refl y) reverse)
  · exact (mag.ancestral y x paired).2 (.tail (.refl x) arrow)

private theorem marked_arrival {g : Diagram V} (mag : BaseMAG g) {x y : V} (here : HeadInto g x y) :
    ∃ mark, markedEdge g x mark y true ∧ (HeadInto g y x → mark = true) := by
  rcases here with arrow | paired
  · exact ⟨false, .inl ⟨rfl,rfl,arrow⟩, fun opposite => (actual_arrow_excludes_head mag arrow opposite).elim⟩
  · exact ⟨true, .inr (.inr ⟨rfl,rfl,paired⟩), fun _ => rfl⟩

private theorem realized_prefix (mag : BaseMAG candidate) (respects : RespectsMarks marks candidate)
    {s p t : V} {prior : List V} (recorded : ColliderParentPrefix marks t s prior p) :
    ∃ start, MixedWalk candidate (ParentCollider candidate t) s start p true prior ∧
      (HeadInto candidate (prior.headD p) s → start = true) := by
  induction recorded with
  | edge known =>
    obtain ⟨mark, edge, reads⟩ := marked_arrival mag (respects.heads _ _ known)
    exact ⟨mark, .edge edge, reads⟩
  | prepend known parent reverse _ ih =>
    obtain ⟨mark, edge, reads⟩ := marked_arrival mag (respects.heads _ _ known)
    obtain ⟨next, tail, recognizes⟩ := ih
    have nextHead := recognizes (respects.heads _ _ reverse)
    subst next
    exact ⟨mark, .prepend edge ⟨rfl,rfl,respects.arrows _ _ parent⟩ tail, reads⟩

theorem recorded_antecedent_realized (mag : BaseMAG candidate)
    (respects : RespectsMarks marks candidate) (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj candidate x y)
    {s p c t : V} {prior : List V} (antecedent : DiscriminatingAntecedent base marks s p c t prior) :
    Discriminates candidate s p c t prior := by
  obtain ⟨start, earlier, _⟩ := realized_prefix mag respects antecedent.prefixPath
  obtain ⟨finish, last, _⟩ := marked_arrival mag (respects.heads _ _ antecedent.toParent)
  have assembled := earlier.join
    (show ParentCollider candidate t p true true from ⟨rfl,rfl,respects.arrows _ _ antecedent.parent⟩)
    (.edge (ScoredActiveSplices.flip_marked_edge last))
  exact ⟨antecedent.simple, fun e => antecedent.nonadjacent ((skeleton s t).mpr e),
    ⟨start, finish, assembled⟩, (skeleton c t).mp antecedent.final⟩

theorem recorded_antecedent_status_agrees (mag : BaseMAG base) (other : BaseMAG candidate)
    (first : RespectsMarks marks base) (second : RespectsMarks marks candidate)
    (saturated : Saturated base marks) {s p c t : V} {prior : List V}
    (antecedent : DiscriminatingAntecedent base marks s p c t prior) :
    TripleCollider base p c t ↔ TripleCollider candidate p c t := by
  have determined : marks.heads t c ∨ marks.arrows c t := by
    apply Classical.byContradiction
    intro absent
    have circle : marks.circleAt t c := ⟨fun head => absent (.inl head), fun arrow => absent (.inr arrow)⟩
    by_cases collider : TripleCollider base p c t
    · exact saturated _ _ (.r4Collider antecedent circle collider)
    · exact saturated _ _ (.r4Noncollider antecedent circle collider)
  rcases determined with head | tail
  · have otherHead : marks.heads p c := by
      apply Classical.byContradiction
      intro absent
      have noTail : ¬ marks.arrows c p := by
        intro opposing
        have reaches : Ancestor base.directed c t :=
          .tail (.tail (.refl c) (first.arrows _ _ opposing)) (first.arrows _ _ antecedent.parent)
        rcases first.heads _ _ head with direct | pair
        · exact mag.acyclic t c direct reaches
        · exact (mag.ancestral t c pair).2 reaches
      have adjacent : GraphAdj base p c := by
        rcases first.heads _ _ antecedent.toParent with backwards | paired
        · exact .inr (.inl backwards)
        · exact .inr (.inr (paired.elim Or.inr Or.inl))
      exact saturated _ _ (.r2TailHead antecedent.parent head adjacent ⟨absent,noTail⟩)
    exact ⟨fun _ => ⟨second.heads _ _ otherHead, second.heads _ _ head⟩,
      fun _ => ⟨first.heads _ _ otherHead, first.heads _ _ head⟩⟩
  · exact ⟨fun collider => (actual_arrow_excludes_head mag (first.arrows _ _ tail) collider.2).elim,
      fun collider => (actual_arrow_excludes_head other (second.arrows _ _ tail) collider.2).elim⟩

/-- A path whose parent-collider heads have been recorded may start on
either side. Saturation then fixes its parent edges and terminal status. -/
theorem discriminating_paths_of_saturated_marks (mag : BaseMAG base) (other : BaseMAG candidate)
    (run : OrientationRun base marks) (saturated : Saturated base marks)
    (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj candidate x y)
    (respects : RespectsMarks marks candidate)
    {s p c t : V} {prior : List V}
    (path : Discriminates base s p c t prior ∨ Discriminates candidate s p c t prior)
    (recorded : Triples (RecordedCollider marks) s (prior ++ [p]) c) :
    Discriminates base s p c t prior ∧ Discriminates candidate s p c t prior ∧
      (TripleCollider base p c t ↔ TripleCollider candidate p c t) := by
  have original := orientation_run_respects_marks mag run
  have antecedent : DiscriminatingAntecedent base marks s p c t prior :=
    path.elim
      (fun sourcePath => saturated_recognizes_discriminating_antecedent mag saturated (fun _ _ => Iff.rfl)
        original.heads sourcePath recorded)
      (fun targetPath => saturated_recognizes_discriminating_antecedent other saturated skeleton
        respects.heads targetPath recorded)
  exact ⟨recorded_antecedent_realized mag original (fun _ _ => Iff.rfl) antecedent,
    recorded_antecedent_realized other respects skeleton antecedent,
    recorded_antecedent_status_agrees mag other original respects saturated antecedent⟩

#print axioms discriminating_paths_of_saturated_marks

end CtfLean.SaturatedMarkDiscrimination
