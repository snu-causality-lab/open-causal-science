import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedAugmentationRoutes

namespace CtfLean.RecordedAugmentationSpouses

open BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence OrientationRuleRun OrientationRuleSaturation
open SaturatedMarkDiscrimination RecordedCircleCompletion RecordedCompletionPaths RecordedAugmentationRoutes

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem spouse_chain_step (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) (balance : RecordedHeadBalance base marks) {x y z : V}
    (xz : x ≠ z) (pair : Spouses (recordedHeadAugment base marks) x y)
    (arrow : (recordedHeadAugment base marks).directed y z) (adj : GraphAdj base x z) :
    (recordedHeadAugment base marks).directed x z ∨ Spouses (recordedHeadAugment base marks) x z := by
  have hx := (augmented_pair_heads pair).1
  apply recorded_head_in_augmentation mag run
  by_cases fixed : marks.arrows y z
  · apply Classical.byContradiction
    intro notHead
    have actual := orientation_run_respects_marks mag run
    have notReverse : ¬ marks.arrows z x := fun opposite =>
      (mag.ancestral _ _ (augmented_pair_is_base_pair mag run pair)).2
        (.tail (.tail (.refl _) (actual.arrows _ _ fixed)) (actual.arrows _ _ opposite))
    exact sat _ _ (.r2HeadTail hx fixed adj ⟨notHead,notReverse⟩)
  · exact balance x y z xz hx arrow.1 ⟨(augmented_arrow_heads arrow).2,fixed⟩

inductive AugmentedSpouseRoute (base : Diagram V) (marks : Marks V) : V → List V → V → Prop
  | here (x : V) : AugmentedSpouseRoute base marks x [] x
  | step : Spouses (recordedHeadAugment base marks) x y → AugmentedSpouseRoute base marks y rest t →
      AugmentedSpouseRoute base marks x (y :: rest) t

private inductive TailHistory (base : Diagram V) (marks : Marks V) (z : V) : V → List V → Prop
  | variableTail : (recordedHeadAugment base marks).directed x z → ¬ marks.arrows x z → TailHistory base marks z x []
  | invariantTail : Spouses (recordedHeadAugment base marks) y x → marks.arrows y z →
      TailHistory base marks z x prior → TailHistory base marks z y (x :: prior)

private theorem TailHistory.to_parent_run {z x s : V} {past : List V}
    (history : TailHistory base marks z x past) (incoming : Spouses (recordedHeadAugment base marks) s x) :
    ∃ inside final, x :: past = inside ++ [final] ∧
      RecordedParentSpouseRun base marks z s inside final ∧
      (recordedHeadAugment base marks).directed final z ∧ ¬ marks.arrows final z := by
  induction history generalizing s with
  | variableTail edge variableAtTail => exact ⟨[], _, rfl, .edge incoming, edge, variableAtTail⟩
  | invariantTail backward fixed _ ih =>
    obtain ⟨inside, final, eq, run, edge, variableAtTail⟩ := ih backward
    exact ⟨_ :: inside, final, congrArg (List.cons _) eq, .prepend incoming fixed run, edge, variableAtTail⟩

private theorem last_of_nonempty {xs : List V} (nonempty : xs ≠ []) : ∃ prior last, xs = prior ++ [last] := by
  induction xs with
  | nil => exact (nonempty rfl).elim
  | cons x rest ih =>
    by_cases restEmpty : rest = []
    · exact ⟨[], x, by rw [restEmpty]; rfl⟩
    · obtain ⟨prior, last, eq⟩ := ih restEmpty
      exact ⟨x :: prior, last, congrArg (List.cons x) eq⟩

private theorem flipped_spouses {g : Diagram V} {a b : V} (pair : Spouses g a b) : Spouses g b a :=
  pair.elim Or.inr Or.inl

private theorem move_to_after (x : V) (before after : List V) :
    (x :: (before ++ after)).Perm (before ++ x :: after) := by
  induction before with
  | nil => exact .refl _
  | cons y rest ih => exact (List.Perm.swap y x _).trans (.cons y ih)

private theorem invariant_spouse_scan_from_history (mag : BaseMAG base) (run : OrientationRun base marks) (sat : Saturated base marks)
    (balance : RecordedHeadBalance base marks)
    {z start final : V} {after : List V} (route : AugmentedSpouseRoute base marks start after final)
    {past : List V} (history : TailHistory base marks z start past)
    (starts : (recordedHeadAugment base marks).directed start z)
    (simple : (start :: (after ++ (past ++ [z]))).Nodup) :
    (∃ found ∈ after, Spouses (recordedHeadAugment base marks) found z) ∨ (recordedHeadAugment base marks).directed final z := by
  induction route generalizing past with
  | here => exact .inr starts
  | @step x y rest t forward next ih =>
    have yz : y ≠ z := by
      intro eq
      subst y
      have remaining := (List.nodup_cons.mp (List.nodup_cons.mp simple).2).1
      apply remaining
      exact List.mem_append_right rest (List.mem_append_right past List.mem_cons_self)
    have appears : GraphAdj base y z := by
      apply Classical.byContradiction
      intro absent
      have reversed := flipped_spouses forward
      cases history with
      | variableTail edge varies =>
        exact absent (recorded_head_then_circle_shields sat yz (augmented_pair_heads reversed).1
          edge.1 ⟨(augmented_arrow_heads edge).2,varies⟩)
      | invariantTail backward fixed earlier =>
        rename_i previous older
        obtain ⟨inside, anchor, eq, parentRun, edge, varies⟩ :=
          (TailHistory.invariantTail backward fixed earlier : TailHistory base marks z x (previous :: older)).to_parent_run reversed
        have nonempty : inside ≠ [] := by
          intro empty
          subst inside
          cases eq
        obtain ⟨prior, predecessor, form⟩ := last_of_nonempty nonempty
        subst inside
        apply recorded_parent_spouse_run_forbids_terminal_circle sat parentRun ?_ absent edge varies
        have swapped : (y :: x :: (rest ++ ((previous :: older) ++ [z]))).Nodup :=
          (List.Perm.nodup_iff (List.Perm.swap y x _)).mp simple
        have part : (y :: x :: ((previous :: older) ++ [z])).Nodup :=
          ((List.sublist_append_right rest ((previous :: older) ++ [z])).cons_cons x |>.cons_cons y).nodup swapped
        rw [← List.cons_append, eq, List.append_assoc] at part
        simpa only [List.append_assoc, List.singleton_append] using part
    rcases spouse_chain_step mag run sat balance yz
      (flipped_spouses forward) starts appears with nextArrow | shortcut
    · have result : (∃ found ∈ rest, Spouses (recordedHeadAugment base marks) found z) ∨
          (recordedHeadAugment base marks).directed t z := by
        by_cases fixed : marks.arrows y z
        · have arranged : (y :: (rest ++ ((x :: past) ++ [z]))).Nodup := by
            have perm := (move_to_after x rest (past ++ [z])).cons y
            exact perm.nodup_iff.mp ((List.Perm.nodup_iff (List.Perm.swap y x _)).mp simple)
          exact ih (.invariantTail (flipped_spouses forward) fixed history) nextArrow arranged
        · have slight := (List.nodup_cons.mp simple).2
          have ordered : (y :: (rest ++ ([] ++ [z]))).Nodup := by
            have shorter := (List.sublist_append_right past [z]).append_left rest
            exact (shorter.cons_cons y).nodup slight
          exact ih (.variableTail nextArrow fixed) nextArrow ordered
      rcases result with ⟨meeting, has, spouse⟩ | endpoint
      · exact .inl ⟨meeting, List.mem_cons_of_mem _ has, spouse⟩
      · exact .inr endpoint
    · exact .inl ⟨y, List.mem_cons_self, shortcut⟩

/-- Along a simple invariant-spouse chain avoiding z, a variable tail
into z forces a later invariant spouse of z or an arrow into z at the end. -/
theorem variable_tail_spouse_route_scan (mag : BaseMAG base) (run : OrientationRun base marks) (sat : Saturated base marks)
    (balance : RecordedHeadBalance base marks)
    {z start final : V} {after : List V} (route : AugmentedSpouseRoute base marks start after final)
    (starts : (recordedHeadAugment base marks).directed start z) (variableTail : ¬ marks.arrows start z)
    (simple : (start :: (after ++ [z])).Nodup) :
    (∃ found ∈ after, Spouses (recordedHeadAugment base marks) found z) ∨ (recordedHeadAugment base marks).directed final z :=
  invariant_spouse_scan_from_history mag run sat balance route
    (.variableTail starts variableTail) starts simple

#print axioms variable_tail_spouse_route_scan

end CtfLean.RecordedAugmentationSpouses
