import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OrientationRuleRun
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalCoverFromOrientationSupport

/-! Exhaustive rule runs terminate on a finite vertex set. Only coverage
of all invariant arrowheads by their terminal marks is used externally. -/

namespace CtfLean.OrientationRuleSaturation

open BowDownward LatentProjection FiniteExogenous
open OrientationRuleRun LoyalMAGCompletion ShortestDirectedRoutes

variable {V : Type} {base : Diagram V}

/-- All arrowhead and tail writing rules have been exhausted. -/
def Saturated (base : Diagram V) (marks : Marks V) : Prop :=
  ∀ hs ds, ¬ RuleStep base marks hs ds

private theorem rule_adds_a_mark {marks : Marks V} {hs ds : List (V × V)}
    (rule : RuleStep base marks hs ds) :
    (∃ x y, ¬ marks.heads x y ∧ (marks.add hs ds).heads x y) ∨
    (∃ x y, ¬ marks.arrows x y ∧ (marks.add hs ds).arrows x y) := by
  cases rule with
  | r1 _ _ _ _ circle =>
    exact .inr ⟨_, _, circle.2, .inr List.mem_cons_self⟩
  | r2TailHead _ _ _ circle =>
    exact .inl ⟨_, _, circle.1, .inr List.mem_cons_self⟩
  | r2HeadTail _ _ _ circle =>
    exact .inl ⟨_, _, circle.1, .inr List.mem_cons_self⟩
  | r3 _ _ _ _ _ _ _ _ _ circle =>
    exact .inl ⟨_, _, circle.1, .inr List.mem_cons_self⟩
  | r4Noncollider _ circle _ =>
    exact .inr ⟨_, _, circle.2, .inr List.mem_cons_self⟩
  | r4Collider _ circle _ =>
    exact .inl ⟨_, _, circle.1, .inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private noncomputable def missingCount {A : Type} (test : A → Prop) (sample : List A) : Nat := by
  classical exact sample.countP (fun x => decide (¬ test x))

private theorem missing_count_monotone {A : Type} {test wider : A → Prop}
    (includes : ∀ a, test a → wider a) (sample : List A) :
    missingCount wider sample ≤ missingCount test sample := by
  classical
  apply List.countP_mono_left
  intro x _ missing
  exact decide_eq_true (fun e => of_decide_eq_true missing (includes x e))

private theorem missing_count_strict {A : Type} {test wider : A → Prop}
    (includes : ∀ a, test a → wider a) {sample : List A}
    {a : A} (member : a ∈ sample) (wasMissing : ¬ test a) (newlyRecorded : wider a) :
    missingCount wider sample < missingCount test sample := by
  classical
  obtain ⟨before, after, eq⟩ := List.append_of_mem member
  rw [eq]
  have beforeBound := missing_count_monotone includes before
  have suffix := missing_count_monotone includes after
  have yesBefore : decide (¬ test a) = true := decide_eq_true wasMissing
  have noAfter : decide (¬ wider a) = false := decide_eq_false (fun e => e newlyRecorded)
  simp only [missingCount, List.countP_append, List.countP_cons, yesBefore, noAfter,
    ite_false, ite_true, Bool.false_eq_true] at beforeBound suffix ⊢
  omega

private noncomputable def measure (marks : Marks V) (pairs : List (V × V)) : Nat :=
  missingCount (fun pair => marks.heads pair.1 pair.2) pairs +
  missingCount (fun pair => marks.arrows pair.1 pair.2) pairs

private theorem measure_decreases {marks : Marks V} {hs ds : List (V × V)}
    (rule : RuleStep base marks hs ds) {pairs : List (V × V)} (everyPair : ∀ x y, (x,y) ∈ pairs) :
    measure (marks.add hs ds) pairs < measure marks pairs := by
  have headInc : ∀ pair : V × V, marks.heads pair.1 pair.2 → (marks.add hs ds).heads pair.1 pair.2 :=
    fun _ e => .inl e
  have arrowInc : ∀ pair : V × V, marks.arrows pair.1 pair.2 → (marks.add hs ds).arrows pair.1 pair.2 :=
    fun _ e => .inl e
  unfold measure
  rcases rule_adds_a_mark rule with ⟨x,y,before,after⟩ | ⟨x,y,before,after⟩
  · have heads := missing_count_strict headInc (everyPair x y) before after
    have arrows := missing_count_monotone arrowInc pairs
    omega
  · have heads := missing_count_monotone headInc pairs
    have arrows := missing_count_strict arrowInc (everyPair x y) before after
    omega

theorem exhaustive_orientation_run_exists (finite : Enumerated V) (base : Diagram V) :
    ∃ marks, OrientationRun base marks ∧ Saturated base marks := by
  classical
  obtain ⟨vertices, enumerate⟩ := finite
  let pairs := vertices.flatMap (fun x => vertices.map (fun y => (x,y)))
  have everyPair (x y : V) : (x,y) ∈ pairs :=
    List.mem_flatMap.mpr ⟨x, enumerate x, List.mem_map.mpr ⟨y, enumerate y, rfl⟩⟩
  have finish (n : Nat) : ∀ current : Marks V, OrientationRun base current →
      measure current pairs = n → ∃ last, OrientationRun base last ∧ Saturated base last := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current run cost
      by_cases someRule : ∃ hs ds, RuleStep base current hs ds
      · obtain ⟨hs, ds, rule⟩ := someRule
        have below : measure (current.add hs ds) pairs < n :=
          cost ▸ measure_decreases rule everyPair
        exact ih _ below (current.add hs ds) (.step run rule) rfl
      · exact ⟨current, run, fun hs ds rule => someRule ⟨hs, ds, rule⟩⟩
  exact finish _ (afterR0 base) .start rfl

/-- Completeness of R0–R4 for an exhausted no-selection MAG run. The
remaining proof obligation is the coverage implication. -/
def ExhaustedArrowheadComplete (base : Diagram V) : Prop :=
  ∀ marks, OrientationRun base marks → Saturated base marks →
    ∀ x y, InvariantHead base x y → marks.heads x y

theorem exhausted_arrowhead_completeness_supplies_orientation_support
    (mag : BaseMAG base) (finite : Enumerated V) (complete : ExhaustedArrowheadComplete base) :
    P1FromOrientationSupport.OrientationRulesSupportAllInvariantHeads base := by
  obtain ⟨marks, run, saturated⟩ := exhaustive_orientation_run_exists finite base
  exact arrowhead_complete_orientation_run_supplies_support mag run (complete marks run saturated)

open WorldTerms HiddenElimination ObservedProjection InducedMAG LEGMarkSchedule LEGResponseRepresentation

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem induced_MAG_has_loyal_representative (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (complete : ExhaustedArrowheadComplete (inducedMAG original visible)) :
    ∃ leg, LoyalEquivalent (inducedMAG original visible) leg ∧
      Nonempty (Representative original visible leg) :=
  LoyalCoverFromOrientationSupport.induced_MAG_has_loyal_representative original visible vertices
    (exhausted_arrowhead_completeness_supplies_orientation_support
      (inducedMAG_is_MAG (visible := visible) original) vertices complete)

#print axioms exhaustive_orientation_run_exists
#print axioms exhausted_arrowhead_completeness_supplies_orientation_support
#print axioms induced_MAG_has_loyal_representative

end CtfLean.OrientationRuleSaturation
