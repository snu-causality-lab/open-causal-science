import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkSelection

/-! Finite iteration of the Zhang–Spirtes mark selector and its application
to the manuscript's LEG-based transfer of structural responses. -/

namespace CtfLean.LEGMarkSchedule

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation FiniteExogenous
open MAGMarkExtension LEGMarkSelection SCMMarkTransfer

variable {V : Type} {g h : Diagram V}

structure SameMarkedEdges (g h : Diagram V) : Prop where
  directed : ∀ x y, g.directed x y ↔ h.directed x y
  spouses : ∀ x y, Spouses g x y ↔ Spouses h x y

theorem SameMarkedEdges.skeleton (same : SameMarkedEdges g h) (x y : V) :
    GraphAdj g x y ↔ GraphAdj h x y :=
  or_congr (same.directed x y) (or_congr (same.directed y x) (same.spouses x y))

private theorem same_marks_of_no_difference (gMAG : BaseMAG g) (hMAG : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (loyal : Subrel h.directed g.directed)
    (noDiff : ¬ ∃ a b, Difference g h a b) : SameMarkedEdges g h := by
  have sameSkeleton := equivalent_same_skeleton gMAG hMAG equivalent
  have reverse : Subrel g.directed h.directed := fun {a b} direct =>
    Classical.byContradiction (fun absent => noDiff ⟨a, b, direct, absent⟩)
  exact ⟨fun _ _ => ⟨fun e => reverse e, fun e => loyal e⟩, fun a b =>
    ⟨preserve_spouse sameSkeleton loyal gMAG,
      preserve_spouse (fun x y => (sameSkeleton x y).symm) reverse hMAG⟩⟩

private theorem markChanged_skeleton {a b : V} (oldArrow : g.directed a b) (x y : V) :
    GraphAdj (markChanged g a b) x y ↔ GraphAdj g x y := by
  classical
  constructor
  · rintro (fwd | rev | bi)
    · exact Or.inl fwd.1
    · exact Or.inr (Or.inl rev.1)
    · rcases bi with (forward | ⟨rfl, rfl⟩) | (reverse | ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl forward))
      · exact Or.inl oldArrow
      · exact Or.inr (Or.inr (Or.inr reverse))
      · exact Or.inr (Or.inl oldArrow)
  · rintro (fwd | rev | bi)
    · by_cases removed : x = a ∧ y = b
      · exact Or.inr (Or.inr (Or.inl (Or.inr removed)))
      · exact Or.inl ⟨fwd, removed⟩
    · by_cases removed : y = a ∧ x = b
      · exact Or.inr (Or.inr (Or.inr (Or.inr removed)))
      · exact Or.inr (Or.inl ⟨rev, removed⟩)
    · exact Or.inr (Or.inr (bi.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))))

theorem reverse_mark_change {a b : V} (oldArrow : g.directed a b) :
    ChangesMark (markChanged g a b) g a b := by
  classical
  refine ⟨Or.inl (Or.inr ⟨rfl, rfl⟩), ?_, markChanged_skeleton oldArrow⟩
  intro x y
  constructor
  · intro direct
    by_cases removed : x = a ∧ y = b
    · exact Or.inr removed
    · exact Or.inl ⟨direct, removed⟩
  · rintro (kept | ⟨rfl, rfl⟩)
    · exact kept.1
    · exact oldArrow

theorem MarkSequence.trans {g h j : Diagram V}
    (first : MarkSequence g h) (second : MarkSequence h j) : MarkSequence g j := by
  induction first with
  | same => exact second
  | step mag changed equivalent _ ih => exact .step mag changed equivalent (ih second)

private theorem filter_length_le {A : Type} (p q : A → Bool)
    (sub : ∀ x, q x = true → p x = true) (items : List A) :
    (items.filter q).length ≤ (items.filter p).length := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons curr later ih =>
    by_cases yesQ : q curr = true
    · have yesP := sub curr yesQ
      simp only [List.filter_cons, yesQ, yesP, ite_true, List.length_cons]
      omega
    · have noQ : q curr = false := by cases eq : q curr <;> simp_all
      cases eq : p curr <;> simp only [List.filter_cons, noQ, eq, Bool.false_eq_true,
        ite_false, ite_true, List.length_cons] <;> omega

private theorem filter_length_lt {A : Type} (p q : A → Bool)
    (sub : ∀ x, q x = true → p x = true) (items : List A) {lost : A}
    (member : lost ∈ items) (old : p lost = true) (new : q lost = false) :
    (items.filter q).length < (items.filter p).length := by
  induction items with
  | nil => exact (List.not_mem_nil member).elim
  | cons curr later ih =>
    rcases List.mem_cons.mp member with eq | laterMem
    · subst curr
      have below := filter_length_le p q sub later
      simp only [List.filter_cons, new, old, Bool.false_eq_true, ite_false,
        ite_true, List.length_cons]
      omega
    · have below := ih laterMem
      by_cases yesQ : q curr = true
      · have yesP := sub curr yesQ
        simp only [List.filter_cons, yesQ, yesP, ite_true, List.length_cons]
        omega
      · have noQ : q curr = false := by cases eq : q curr <;> simp_all
        cases eq : p curr <;> simp only [List.filter_cons, noQ, eq, Bool.false_eq_true,
          ite_false, ite_true, List.length_cons] <;> omega

private noncomputable def arrowCount (g : Diagram V) (items : List (V × V)) : Nat := by
  classical
  exact (items.filter (fun pair => decide (g.directed pair.1 pair.2))).length

private theorem markChanged_count_lt (items : List (V × V)) {a b : V} (member : (a, b) ∈ items)
    (old : g.directed a b) : arrowCount (markChanged g a b) items < arrowCount g items := by
  classical
  unfold arrowCount
  refine filter_length_lt _ _ ?_ _ member ?_ ?_
  · intro pair keeps
    exact decide_eq_true ((of_decide_eq_true keeps).1)
  · exact decide_eq_true old
  · exact decide_eq_false (fun (absurd : DeleteArrow g a b a b) => absurd.2 ⟨rfl, rfl⟩)

/-- Zhang–Spirtes Lemma 1 sufficiency. Selection supplies a stronger
no-discriminating-walk premise than the paper's no-path requirement. -/
def LocalMarkSufficiency (V : Type) : Prop :=
  ∀ (g : Diagram V) (a b : V), BaseMAG g → g.directed a b →
    (¬ Ancestor (DeleteArrow g a b) a b) → ParentsAndSpouses g a b →
    (¬ HasDiscriminatingPath g a b) →
    BaseMAG (markChanged g a b) ∧ MarkovEquivalent g (markChanged g a b)

/-- Theorem 1's iteration from a source MAG to a loyal equivalent one.
The initial diagram on the resulting chain has exactly the starting
mathematical edge marks. This permits either orientation of the internal
storage for a bidirected edge. The final chain uses only bidirected-to-directed changes. -/
theorem sequence_to_subsuming_mag (finite : Enumerated V)
    (localSufficiency : LocalMarkSufficiency V)
    (gMAG : BaseMAG g) (hMAG : BaseMAG h) (equivalent : MarkovEquivalent g h)
    (loyal : Subrel h.directed g.directed) (rank : V → Nat) (ranked : Ranking g rank) :
    ∃ h', SameMarkedEdges h' h ∧ MarkSequence h' g := by
  classical
  obtain ⟨vertices, covers⟩ := finite
  let pairs := vertices.flatMap (fun x => vertices.map (fun y => (x, y)))
  have coversPairs : ∀ a b, (a, b) ∈ pairs := by
    intro a b
    exact List.mem_flatMap.mpr ⟨a, covers a, List.mem_map.mpr ⟨b, covers b, rfl⟩⟩
  have aux (n : Nat) : ∀ (j : Diagram V), arrowCount j pairs = n →
      BaseMAG j → MarkovEquivalent j h → Subrel h.directed j.directed → Ranking j rank →
      ∃ h', SameMarkedEdges h' h ∧ MarkSequence h' j := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j count jMAG eqvp contains increases
      by_cases someDiff : ∃ a b, Difference j h a b
      · obtain ⟨a, b, selected⟩ := choose_difference ⟨vertices, covers⟩ rank someDiff
        have oldArrow := selected.differs.1
        have alternative := selected_arrow_has_no_alternate_path jMAG hMAG
          (equivalent_same_skeleton jMAG hMAG eqvp) contains increases selected
        have included := selected_arrow_parent_and_spouse_inclusions jMAG hMAG eqvp contains increases selected
        have noPath := selected_arrow_has_no_discriminating_path jMAG hMAG eqvp contains increases selected
        obtain ⟨nextMAG, nextEquivalent⟩ := localSufficiency j a b jMAG oldArrow alternative included noPath
        let next := markChanged j a b
        have smaller : arrowCount next pairs < n := count ▸ markChanged_count_lt pairs (coversPairs a b) oldArrow
        have nextContains : Subrel h.directed next.directed := by
          intro x y inH
          refine ⟨contains inH, ?_⟩
          rintro ⟨rfl, rfl⟩
          exact selected.differs.2 inH
        have nextIncreases : Ranking next rank := fun {_ _} e => increases e.1
        obtain ⟨h', same, sequence⟩ := ih _ smaller next rfl nextMAG
          (MarkovEquivalent.trans (MarkovEquivalent.symm nextEquivalent) eqvp) nextContains nextIncreases
        exact ⟨h', same, MarkSequence.trans sequence
          (.step jMAG (reverse_mark_change oldArrow) (MarkovEquivalent.symm nextEquivalent) (.same j))⟩
      · exact ⟨j, same_marks_of_no_difference jMAG hMAG eqvp contains someDiff, .same j⟩
  exact aux _ g rfl gMAG equivalent loyal ranked

/-- Proposition 2's LEG witness relative to the supplied starting MAG. -/
structure LoyalEquivalent (base leg : Diagram V) : Prop where
  mag : BaseMAG leg
  equivalent : MarkovEquivalent base leg
  loyal : Subrel base.directed leg.directed
  invariant : ∀ x y, Spouses leg x y → ∀ other, BaseMAG other →
    MarkovEquivalent base other → Spouses other x y

theorem transfer_projection_across_same_marks {diagram old new : Diagram V}
    (projection : ProjectsTo diagram old) (same : SameMarkedEdges old new) :
    ProjectsTo diagram new :=
  ⟨fun x y => (projection.adjacency x y).trans (same.skeleton x y),
    fun x y => (projection.directed x y).trans (same.directed x y),
    fun x y => (projection.bidirected x y).trans (same.spouses x y)⟩

theorem SameMarkedEdges.symm (same : SameMarkedEdges g h) : SameMarkedEdges h g :=
  ⟨fun x y => (same.directed x y).symm, fun x y => (same.spouses x y).symm⟩

open WorldTerms HiddenElimination ObservedProjection

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}

/-- The model-class inclusion for a given LEG, with the remaining
single-mark sufficiency premise stated separately. -/
theorem response_transfer_to_loyal_mag {graph : Graph Full}
    (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (finite : Enumerated (Observed visible)) (localSufficiency : LocalMarkSufficiency (Observed visible))
    {base leg : Diagram (Observed visible)} (projection : ProjectsTo (ordinaryProjection scm visible) base)
    (baseMAG : BaseMAG base) (witness : LoyalEquivalent base leg)
    (rank : Observed visible → Nat) (ranked : Ranking leg rank) :
    ∃ (finalGraph : Graph Full) (final : RootSCM Value RootValue finalGraph),
      ProjectsTo (ordinaryProjection final visible) leg ∧
        (∀ state hard x, runHard final.toModel state hard x = runHard scm.toModel state hard x) := by
  obtain ⟨base', same, chain⟩ := sequence_to_subsuming_mag finite localSufficiency witness.mag baseMAG
    (MarkovEquivalent.symm witness.equivalent) witness.loyal rank ranked
  exact sequence_transfer scm visible (transfer_projection_across_same_marks projection same.symm) chain

#print axioms reverse_mark_change
#print axioms sequence_to_subsuming_mag
#print axioms response_transfer_to_loyal_mag

end CtfLean.LEGMarkSchedule
