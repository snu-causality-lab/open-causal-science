import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedHeadBalanceCases

/-! Last writers for raw orientation marks, and the reduction of CP1
to the R4 collider head from the discriminating path's target. -/

namespace CtfLean.RecordedBalanceSupport

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkEquivalence LEGRanking ShortestDirectedRoutes
open OrientationRuleRun OrientationRuleSaturation SaturatedMarkDiscrimination RecordedCircleCompletion
open RecordedHeadBalanceCases

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem prefix_mono {other : Marks V}
    (heads : ∀ x y, marks.heads x y → other.heads x y)
    (arrows : ∀ x y, marks.arrows x y → other.arrows x y)
    {s t p : V} {prior : List V} (route : ColliderParentPrefix marks t s prior p) :
    ColliderParentPrefix other t s prior p := by
  induction route with
  | edge mark => exact .edge (heads _ _ mark)
  | prepend incoming parent outgoing _ ih =>
    exact .prepend (heads _ _ incoming) (arrows _ _ parent) (heads _ _ outgoing) ih

private theorem antecedent_mono {other : Marks V}
    (heads : ∀ x y, marks.heads x y → other.heads x y)
    (arrows : ∀ x y, marks.arrows x y → other.arrows x y)
    {s p c t : V} {prior : List V} (rule : DiscriminatingAntecedent base marks s p c t prior) :
    DiscriminatingAntecedent base other s p c t prior :=
  ⟨prefix_mono heads arrows rule.prefixPath, arrows _ _ rule.parent, heads _ _ rule.toParent,
    rule.final, rule.simple, rule.nonadjacent⟩

inductive HeadSupport (base : Diagram V) (marks : Marks V) : V → V → Prop
  | r0 : UnshieldedCollider base x y w → HeadSupport base marks x y
  | r1 : marks.heads w x → marks.arrows x y → w ≠ y →
      (¬ GraphAdj base w y) → HeadSupport base marks x y
  | tailHead : marks.arrows x w → marks.heads w y → HeadSupport base marks x y
  | headTail : marks.heads x w → marks.arrows w y → HeadSupport base marks x y
  | r3 : marks.heads u y → marks.heads v y → u ≠ v → (¬ GraphAdj base u v) →
      GraphAdj base u x → GraphAdj base v x → (¬ TripleCollider base u x v) → HeadSupport base marks x y
  | r4FromTarget : DiscriminatingAntecedent base marks s p c t prior → marks.heads p c →
      marks.heads c t → HeadSupport base marks t c

private theorem support_mono {other : Marks V}
    (heads : ∀ x y, marks.heads x y → other.heads x y)
    (arrows : ∀ x y, marks.arrows x y → other.arrows x y)
    {x y : V} (support : HeadSupport base marks x y) : HeadSupport base other x y := by
  cases support with
  | r0 coll => exact .r0 coll
  | r1 fromW parent distinct unshielded => exact .r1 (heads _ _ fromW) (arrows _ _ parent) distinct unshielded
  | tailHead arrow head => exact .tailHead (arrows _ _ arrow) (heads _ _ head)
  | headTail head arrow => exact .headTail (heads _ _ head) (arrows _ _ arrow)
  | r3 left right different absent ux vx noncollider =>
    exact .r3 (heads _ _ left) (heads _ _ right) different absent ux vx noncollider
  | r4FromTarget rule other back =>
    exact .r4FromTarget (antecedent_mono heads arrows rule) (heads _ _ other) (heads _ _ back)

theorem recorded_head_has_support (mag : BaseMAG base) (run : OrientationRun base marks)
    {x y : V} (head : marks.heads x y) : HeadSupport base marks x y := by
  induction run with
  | start =>
    obtain ⟨_, collider⟩ := head
    exact .r0 collider
  | @step before addHeads addArrows previous move ih =>
    rcases head with old | wrote
    · exact support_mono (fun _ _ e => Or.inl e) (fun _ _ e => Or.inl e) (ih old)
    · cases move with
      | r1 incoming _ different absent _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp wrote)
        exact .r1 (.inl incoming) (.inr List.mem_cons_self) different absent
      | r2TailHead first second _ _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp wrote)
        exact .tailHead (.inl first) (.inl second)
      | r2HeadTail first second _ _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp wrote)
        exact .headTail (.inl first) (.inl second)
      | @r3 u _ v _ left right different absent ux vx _ circle _ _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp wrote)
        have persistence := (orientation_run_marks_sound mag previous).2.2
        have notCollider : ¬ TripleCollider base u x v := fun both =>
          circle.1 (persistence _ _ ⟨v,different,absent,both⟩)
        exact .r3 (.inl left) (.inl right) different absent ux vx notCollider
      | r4Noncollider antecedent _ _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp wrote)
        exact .headTail (.inl antecedent.toParent) (.inl antecedent.parent)
      | r4Collider antecedent _ _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at wrote
        rcases wrote with eq | eq | eq | eq
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .tailHead (.inl antecedent.parent) (.inr (by simp))
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .r4FromTarget (antecedent_mono (fun _ _ e => Or.inl e) (fun _ _ e => Or.inl e) antecedent)
            (.inr (by simp)) (.inr (by simp))
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .headTail (.inl antecedent.toParent) (.inl antecedent.parent)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact support_mono (fun _ _ e => Or.inl e) (fun _ _ e => Or.inl e) (ih antecedent.toParent)

/-- The sole last-writer case not covered by the local balance reductions. -/
def NoR4TargetFailure (base : Diagram V) (marks : Marks V) : Prop :=
  ∀ s p c t z prior, HeadBalanceFailure base marks t c z →
    DiscriminatingAntecedent base marks s p c t prior → marks.heads p c → marks.heads c t → False

def NoR4TargetFailureAtMinimalCenter (base : Diagram V) (marks : Marks V) : Prop :=
  ∀ s p c t z prior, HeadBalanceFailure base marks t c z →
    DiscriminatingAntecedent base marks s p c t prior → marks.heads p c → marks.heads c t →
    (∀ r q, marks.arrows q c → r ≠ z → marks.heads r q →
      GraphAdj base q z → marks.circleAt z q → marks.heads r z) → False

private theorem bound_ranks (nodes : List V) (rank : V → Nat) :
    ∃ bound, ∀ x ∈ nodes, rank x ≤ bound := by
  induction nodes with
  | nil => exact ⟨0, by simp⟩
  | cons x rest ih =>
    obtain ⟨bound, contains⟩ := ih
    refine ⟨max (rank x) bound, ?_⟩
    intro u member
    rcases List.mem_cons.mp member with rfl | appears
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (contains u appears) (Nat.le_max_right _ _)

/-- All other last writers reduce the lexicographic rank of a counterexample. -/
theorem recorded_head_balance_of_R4_minimal_target_case (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (saturated : Saturated base marks)
    (hard : NoR4TargetFailureAtMinimalCenter base marks) : RecordedHeadBalance base marks := by
  obtain ⟨rank, increases⟩ := finite_acyclic_has_ranking finite base (fun _ _ e => mag.acyclic _ _ e)
  obtain ⟨nodes, covers⟩ := finite
  obtain ⟨cap, limited⟩ := bound_ranks nodes rank
  let score (x y : V) : Nat := rank y * (cap + 1) + (cap - rank x)
  have earlier {x w y : V} (arrow : base.directed w y) :
      ∀ u, score u w < score x y := by
    intro u
    have inc := increases arrow
    have jump : (rank w + 1) * (cap + 1) ≤ rank y * (cap + 1) :=
      Nat.mul_le_mul_right _ inc
    rw [Nat.add_mul, Nat.one_mul] at jump
    unfold score
    omega
  have later {x w y : V} (arrow : base.directed x w) : score w y < score x y := by
    have inc := increases arrow
    have high := limited w (covers w)
    unfold score
    omega
  have reads := orientation_run_respects_marks mag run
  have none (n : Nat) : ∀ x y z, score x y = n → HeadBalanceFailure base marks x y z → False := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y z position failure
      cases recorded_head_has_support mag run failure.incoming with
      | r0 coll => exact no_R0_balance_failure mag run saturated failure coll
      | r1 fromW parent different unshielded =>
        exact ih _ (position ▸ earlier (reads.arrows _ _ parent) _) _ _ _ rfl
          (R1_balance_failure_has_earlier_center run saturated failure fromW parent unshielded different)
      | tailHead arrow head =>
        exact ih _ (position ▸ later (reads.arrows _ _ arrow)) _ _ _ rfl
          (R2_tail_head_balance_failure_has_later_source saturated failure arrow head)
      | headTail head parent =>
        exact ih _ (position ▸ earlier (reads.arrows _ _ parent) _) _ _ _ rfl
          (R2_head_tail_balance_failure_has_earlier_center run saturated failure head parent)
      | r3 left right different unshielded ux vx collider =>
        exact no_R3_balance_failure mag run saturated failure left right different unshielded ux vx collider
      | r4FromTarget antecedent other reverse =>
        refine hard _ _ _ _ _ _ failure antecedent other reverse ?_
        intro r q parent distinct head edge circle
        apply Classical.byContradiction
        intro missing
        exact ih _ (position ▸ earlier (reads.arrows _ _ parent) _) _ _ _ rfl
          ⟨distinct,head,edge,circle,missing⟩
  intro x y z distinct head edge circle
  apply Classical.byContradiction
  intro failed
  exact none _ x y z rfl ⟨distinct,head,edge,circle,failed⟩

theorem recorded_head_balance_of_R4_target_case (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (saturated : Saturated base marks)
    (hard : NoR4TargetFailure base marks) : RecordedHeadBalance base marks :=
  recorded_head_balance_of_R4_minimal_target_case mag finite run saturated
    (fun _ _ _ _ _ _ failure antecedent other reverse _ => hard _ _ _ _ _ _ failure antecedent other reverse)

#print axioms recorded_head_has_support
#print axioms recorded_head_balance_of_R4_target_case

end CtfLean.RecordedBalanceSupport
