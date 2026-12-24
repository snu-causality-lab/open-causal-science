import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1FromOrientationSupport

/-! Translating the final discriminating-path orientation into the
support used by the invariant-head proof. -/

namespace CtfLean.OrientationTraceSupport

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders InvariantOrderedColliders
open InvariantDiscriminatingPrefix InvariantDiscriminatingMark P1FromOrientationSupport
open LoyalHeadSaturatedPaths HeadSaturatedSpouseScan

variable {V : Type} {base : Diagram V}

private theorem adj_of_head (mag : BaseMAG base) {x y : V} (head : InvariantHead base x y) : GraphAdj base x y :=
  (head base mag (fun _ _ _ _ _ _ => Iff.rfl)).elim Or.inl (fun e => .inr (.inr e))

private theorem pair_of_heads (mag : BaseMAG base) {x y : V}
    (forward : InvariantHead base x y) (reverse : InvariantHead base y x) : Spouses (headSaturated base) x y :=
  .inl ⟨adj_of_head mag forward, forward, reverse⟩

private theorem parent's_prefix {s t last q : V} {inside : List V}
    (path : InvariantParentColliderPrefix base t s inside last) (member : q ∈ inside) :
    ∃ earlier later, inside = earlier ++ q :: later ∧
      InvariantParentColliderPrefix base t s earlier q ∧ InvariantTail base q t := by
  induction path with
  | edge => exact (List.not_mem_nil member).elim
  | @prepend s u rest last head parent other suffix ih =>
    rcases List.mem_cons.mp member with eq | deeper
    · subst q
      exact ⟨[], rest, rfl, .edge head, parent⟩
    · obtain ⟨earlier, later, form, initial, parentQ⟩ := ih deeper
      have sameHead : earlier.headD q = rest.headD last := by
        rw [form]
        cases earlier <;> rfl
      exact ⟨u :: earlier, later, congrArg (List.cons u) form,
        .prepend head parent (sameHead.symm ▸ other) initial, parentQ⟩

private theorem spine_all_spouses (mag : BaseMAG base) {s t last : V} {inside : List V}
    (path : InvariantParentColliderPrefix base t s inside last)
    (departs : InvariantHead base (inside.headD last) s) :
    InvariantSpouseRoute base s (inside ++ [last]) last := by
  induction path with
  | edge first =>
    exact .step (pair_of_heads mag first departs) (.here _)
  | prepend first _ back _ ih =>
    exact .step (pair_of_heads mag first departs) (ih back)

/-- A discriminating path made wholly of already fixed parent/collider
marks supplies the reversed discriminating support. -/
theorem collider_prefix_supplies_reversed_support (mag : BaseMAG base)
    {s t c : V} {inside : List V} (stem : InvariantParentColliderPrefix base t s inside c)
    (nonempty : inside ≠ [])
    (simple : (s :: (inside ++ [c,t])).Nodup) (separated : ¬ GraphAdj base s t)
    (head : InvariantHead base c t) : ReversedDiscriminatingSupport base t c := by
  cases stem with
  | edge => exact (nonempty rfl).elim
  | @prepend _ first rest _ arrival firstParent reverse continuation =>
    have all := InvariantParentColliderPrefix.prepend arrival firstParent reverse continuation
    refine ⟨s, first, rest ++ [c], first :: rest, arrival, spine_all_spouses mag continuation reverse, ?_,
      all, ?_, separated, head⟩
    · simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using simple
    · intro q appears notCenter
      have parentMember : q ∈ first :: rest := by
        have union : q ∈ (first :: rest) ++ [c] := appears
        rcases List.mem_append.mp union with prior | last
        · exact prior
        · exact (notCenter (List.mem_singleton.mp last)).elim
      obtain ⟨earlier, later, split, fromSource, direct⟩ := parent's_prefix all parentMember
      refine ⟨earlier, fromSource, direct, ?_, ?_⟩
      · have subseq : (earlier ++ [q,t]).Sublist ((first :: rest) ++ [c,t]) := by
          rw [split, List.append_assoc]
          apply List.Sublist.append_left
          apply List.Sublist.cons_cons
          exact ((List.Sublist.refl [t]).cons c).trans (List.sublist_append_right later [c,t])
        exact (subseq.cons_cons s).nodup simple
      · intro q inEarlier
        have parentSeen : q ∈ first :: rest := split.symm ▸ List.mem_append_left _ inEarlier
        show q ∈ first :: (rest ++ [c])
        exact (show q ∈ (first :: rest) ++ [c] from List.mem_append_left _ parentSeen)

private theorem final_head_markable {g : Diagram V} {p c : V} (head : HeadInto g c p) :
    ∃ endMark, markedEdge g p true c endMark := by
  rcases head with reverse | pair
  · exact ⟨false, .inr (.inl ⟨rfl, rfl, reverse⟩)⟩
  · exact ⟨true, .inr (.inr ⟨rfl, rfl, pair.elim Or.inr Or.inl⟩)⟩

/-- The invariant marks present before an R4 application. The final
head into the last parent is already known; the incidence at the
discriminated center can still be unresolved. -/
structure DiscriminatingRuleAntecedent (base : Diagram V) (s p c t : V) (prior : List V) : Prop where
  initial : InvariantParentColliderPrefix base t s prior p
  lastParent : InvariantTail base p t
  entersParent : InvariantHead base c p
  finalAdjacency : GraphAdj base c t
  simple : (s :: (prior ++ [p,c,t])).Nodup
  separated : ¬ GraphAdj base s t

theorem DiscriminatingRuleAntecedent.common_path (mag : BaseMAG base)
    {s p c t : V} {prior : List V} (rule : DiscriminatingRuleAntecedent base s p c t prior) :
    ∀ member, BaseMAG member → MarkovEquivalent base member → Discriminates member s p c t prior := by
  intro member memberMAG equivalent
  obtain ⟨fromSource, before, _⟩ := rule.initial.mixed_parent_route member memberMAG equivalent
  obtain ⟨intoCenter, final⟩ := final_head_markable (rule.entersParent member memberMAG equivalent)
  have formed := before.join (show ParentCollider member t p true true from
    ⟨rfl, rfl, rule.lastParent member memberMAG equivalent⟩) (.edge final)
  have sameSkeleton := equivalent_same_skeleton mag memberMAG equivalent
  exact ⟨rule.simple, fun e => rule.separated ((sameSkeleton s t).mpr e), ⟨fromSource, intoCenter, formed⟩,
    (sameSkeleton c t).mp rule.finalAdjacency⟩

theorem DiscriminatingRuleAntecedent.noncollider_support
    {s p c t : V} {prior : List V} (rule : DiscriminatingRuleAntecedent base s p c t prior)
    (_noncollider : ¬ TripleCollider base p c t) : OrientationSupport base c t :=
  .headTail rule.entersParent rule.lastParent rule.finalAdjacency

theorem DiscriminatingRuleAntecedent.collider_support (mag : BaseMAG base)
    {s p c t : V} {prior : List V} (rule : DiscriminatingRuleAntecedent base s p c t prior)
    (collider : TripleCollider base p c t) :
    OrientationSupport base t c ∧ OrientationSupport base p c ∧ OrientationSupport base c t := by
  classical
  have common := rule.common_path mag
  have stable (member : Diagram V) (memberMAG : BaseMAG member) (equal : MarkovEquivalent base member) :
      TripleCollider member p c t :=
    (equivalent_MAGs_agree_on_discriminated mag memberMAG equal s p c t prior
      (common base mag (fun _ _ _ _ _ _ => Iff.rfl)) (common member memberMAG equal)).mp collider
  have intoCenterP : InvariantHead base p c := fun member memberMAG equal => (stable member memberMAG equal).1
  have intoCenterT : InvariantHead base t c := fun member memberMAG equal => (stable member memberMAG equal).2
  have outToT := P1OrientationSupport.invariant_head_then_tail mag rule.entersParent rule.lastParent rule.finalAdjacency
  have extended := InvariantParentFollowing.InvariantParentColliderPrefix.add_final_spouse rule.initial
    rule.lastParent intoCenterP rule.entersParent
  have reverse := collider_prefix_supplies_reversed_support mag extended (by simp)
    (by simpa only [List.append_assoc, List.singleton_append] using rule.simple) rule.separated outToT
  exact ⟨.reversedDiscrimination reverse, .tailHead rule.lastParent intoCenterT (adj_of_head mag intoCenterP),
    .headTail rule.entersParent rule.lastParent rule.finalAdjacency⟩

/-- The last rule that introduced one arrowhead, with previously marked
incidences stated as invariant real MAG marks. For R1 and R3, the
unshielded noncollider check holds after the initial R0 step. The
mutating orientation procedure and completeness are separate. -/
inductive OrientationRuleWitness (base : Diagram V) : V → V → Prop
  | r0 : UnshieldedCollider base x y w → OrientationRuleWitness base x y
  | r1 : InvariantHead base w x → GraphAdj base x y → w ≠ y → (¬ GraphAdj base w y) →
      (¬ HeadInto base y x) → OrientationRuleWitness base x y
  | r2TailHead : InvariantTail base x w → InvariantHead base w y →
      GraphAdj base x y → OrientationRuleWitness base x y
  | r2HeadTail : InvariantHead base x w → InvariantTail base w y →
      GraphAdj base x y → OrientationRuleWitness base x y
  | r3 : UnshieldedCollider base u y v → GraphAdj base u x → GraphAdj base v x → GraphAdj base x y →
      (¬ (HeadInto base u x ∧ HeadInto base v x)) → OrientationRuleWitness base x y
  | r4Noncollider : DiscriminatingRuleAntecedent base s p c t prior →
      (¬ TripleCollider base p c t) → OrientationRuleWitness base c t
  | r4ColliderFromTarget : DiscriminatingRuleAntecedent base s p c t prior →
      TripleCollider base p c t → OrientationRuleWitness base t c
  | r4ColliderFromParent : DiscriminatingRuleAntecedent base s p c t prior →
      TripleCollider base p c t → OrientationRuleWitness base p c
  | r4ColliderAtTarget : DiscriminatingRuleAntecedent base s p c t prior →
      TripleCollider base p c t → OrientationRuleWitness base c t

/-- The arrowhead-completeness premise in last-rule form. -/
def ArrowheadRuleWitnessComplete (base : Diagram V) : Prop :=
  ∀ x y, InvariantHead base x y → OrientationRuleWitness base x y

theorem orientation_rule_witness_supplies_support (mag : BaseMAG base) {x y : V}
    (rule : OrientationRuleWitness base x y) : OrientationSupport base x y := by
  cases rule with
  | r0 collider => exact .collider collider
  | r1 incoming ending disjoint nonadjacent noHead =>
    have tail := InvariantParentFollowing.unshielded_invariant_arrival_forces_first_parent mag disjoint
      nonadjacent incoming ending (fun invariant => noHead (invariant base mag (fun _ _ _ _ _ _ => Iff.rfl)))
    exact .parent incoming tail nonadjacent
  | r2TailHead tail head adj => exact .tailHead tail head adj
  | r2HeadTail head tail adj => exact .headTail head tail adj
  | r3 original first last chord noncollider =>
    refine .fork original first last chord ?_
    intro member memberMAG same proposed
    have skeleton := equivalent_same_skeleton mag memberMAG same
    have seen := equivalent_MAG_preserves_unshielded memberMAG mag (MarkovEquivalent.symm same)
      ⟨original.1, fun edge => original.2.1 ((skeleton _ _).mpr edge), proposed⟩
    exact noncollider seen.2.2
  | r4Noncollider ending notBoth => exact ending.noncollider_support notBoth
  | r4ColliderFromTarget ending both => exact (ending.collider_support mag both).1
  | r4ColliderFromParent ending both => exact (ending.collider_support mag both).2.1
  | r4ColliderAtTarget ending both => exact (ending.collider_support mag both).2.2

theorem arrowhead_rule_witness_completeness_implies_supports (mag : BaseMAG base)
    (complete : ArrowheadRuleWitnessComplete base) : OrientationRulesSupportAllInvariantHeads base :=
  fun x y invariant => orientation_rule_witness_supplies_support mag (complete x y invariant)

#print axioms collider_prefix_supplies_reversed_support
#print axioms DiscriminatingRuleAntecedent.collider_support
#print axioms arrowhead_rule_witness_completeness_implies_supports

end CtfLean.OrientationTraceSupport
