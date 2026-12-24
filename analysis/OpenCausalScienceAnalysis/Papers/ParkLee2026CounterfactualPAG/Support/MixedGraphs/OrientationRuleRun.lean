import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OrientationTraceSupport

/-! A no-selection FCI orientation run records the first rule that
writes an arrowhead after R0. Soundness and last-rule extraction do not
require the completeness of the run. -/

namespace CtfLean.OrientationRuleRun

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders InvariantOrderedColliders
open InvariantDiscriminatingPrefix InvariantDiscriminatingMark InvariantParentFollowing
open P1OrientationSupport P1OrientationDerivation P1FromOrientationSupport OrientationTraceSupport

variable {V : Type} {base : Diagram V}

structure Marks (V : Type) where
  heads : Rel V
  arrows : Rel V

def afterR0 (base : Diagram V) : Marks V :=
  ⟨fun x y => ∃ w, UnshieldedCollider base x y w, fun _ _ => False⟩

def Marks.circleAt (marks : Marks V) (source target : V) : Prop :=
  ¬ marks.heads source target ∧ ¬ marks.arrows target source

def Marks.add (marks : Marks V) (heads arrows : List (V × V)) : Marks V :=
  ⟨fun x y => marks.heads x y ∨ (x,y) ∈ heads, fun x y => marks.arrows x y ∨ (x,y) ∈ arrows⟩

inductive ColliderParentPrefix (marks : Marks V) (target : V) : V → List V → V → Prop
  | edge : marks.heads x y → ColliderParentPrefix marks target x [] y
  | prepend : marks.heads x y → marks.arrows y target → marks.heads (inside.headD z) y →
      ColliderParentPrefix marks target y inside z → ColliderParentPrefix marks target x (y :: inside) z

structure DiscriminatingAntecedent (base : Diagram V) (marks : Marks V) (s p c t : V) (prior : List V) : Prop where
  prefixPath : ColliderParentPrefix marks t s prior p
  parent : marks.arrows p t
  toParent : marks.heads c p
  final : GraphAdj base c t
  simple : (s :: (prior ++ [p,c,t])).Nodup
  nonadjacent : ¬ GraphAdj base s t

inductive RuleStep (base : Diagram V) (marks : Marks V) : List (V × V) → List (V × V) → Prop
  | r1 : marks.heads w x → GraphAdj base x y → w ≠ y → (¬ GraphAdj base w y) →
      marks.circleAt y x → RuleStep base marks [(x,y)] [(x,y)]
  | r2TailHead : marks.arrows x w → marks.heads w y → GraphAdj base x y →
      marks.circleAt x y → RuleStep base marks [(x,y)] []
  | r2HeadTail : marks.heads x w → marks.arrows w y → GraphAdj base x y →
      marks.circleAt x y → RuleStep base marks [(x,y)] []
  | r3 : marks.heads u y → marks.heads v y → u ≠ v → (¬ GraphAdj base u v) →
      GraphAdj base u x → GraphAdj base v x → GraphAdj base x y →
      marks.circleAt u x → marks.circleAt v x → marks.circleAt x y → RuleStep base marks [(x,y)] []
  | r4Noncollider : DiscriminatingAntecedent base marks s p c t prior →
      marks.circleAt t c → (¬ TripleCollider base p c t) → RuleStep base marks [(c,t)] [(c,t)]
  | r4Collider : DiscriminatingAntecedent base marks s p c t prior →
      marks.circleAt t c → TripleCollider base p c t → RuleStep base marks [(p,c),(t,c),(c,t),(c,p)] []

inductive OrientationRun (base : Diagram V) : Marks V → Prop
  | start : OrientationRun base (afterR0 base)
  | step : OrientationRun base marks → RuleStep base marks heads arrows →
      OrientationRun base (marks.add heads arrows)

private def StableHeads (base : Diagram V) (heads : Rel V) : Prop :=
  ∀ x y, heads x y → InvariantHead base x y ∧ OrientationRuleWitness base x y

private def StableArrows (base : Diagram V) (arrows : Rel V) : Prop :=
  ∀ x y, arrows x y → InvariantTail base x y

private theorem invariant_prefix {marks : Marks V} (heads : StableHeads base marks.heads)
    (arrows : StableArrows base marks.arrows) {s t p : V} {prior : List V}
    (path : ColliderParentPrefix marks t s prior p) : InvariantParentColliderPrefix base t s prior p := by
  induction path with
  | edge arriving => exact .edge (heads _ _ arriving).1
  | prepend head parent reverse _ ih =>
    exact .prepend (heads _ _ head).1 (arrows _ _ parent) (heads _ _ reverse).1 ih

private theorem to_invariant_antecedent {marks : Marks V}
    (heads : StableHeads base marks.heads) (arrows : StableArrows base marks.arrows)
    {s p c t : V} {prior : List V} (rule : DiscriminatingAntecedent base marks s p c t prior) :
    DiscriminatingRuleAntecedent base s p c t prior :=
  ⟨invariant_prefix heads arrows rule.prefixPath, arrows _ _ rule.parent, (heads _ _ rule.toParent).1,
    rule.final, rule.simple, rule.nonadjacent⟩

private theorem tail_is_head {x y : V} (tail : InvariantTail base x y) : InvariantHead base x y :=
  fun member mag equal => .inl (tail member mag equal)

private theorem stable_outcome (mag : BaseMAG base) {marks : Marks V}
    (heads : StableHeads base marks.heads) (arrows : StableArrows base marks.arrows)
    (fromR0 : ∀ x y, (afterR0 base).heads x y → marks.heads x y)
    {es ds : List (V × V)} (step : RuleStep base marks es ds) :
    StableHeads base (fun x y => (x,y) ∈ es) ∧ StableArrows base (fun x y => (x,y) ∈ ds) := by
  have same : MarkovEquivalent base base := fun _ _ _ _ _ _ => Iff.rfl
  cases step with
  | @r1 w x y intoX ending distinct absent circle =>
    have incoming := (heads _ _ intoX).1
    have noHead : ¬ HeadInto base y x := fun would =>
      circle.1 (fromR0 y x ⟨w, distinct.symm, (fun e => absent (by
        rcases e with fwd | back | pair
        · exact .inr (.inl fwd)
        · exact .inl back
        · exact .inr (.inr (pair.elim Or.inr Or.inl)))), would, incoming base mag same⟩)
    have fixed := unshielded_invariant_arrival_forces_first_parent mag distinct absent incoming ending
      (fun inv => noHead (inv base mag same))
    constructor
    · intro a b written
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp written)
      exact ⟨tail_is_head fixed, .r1 incoming ending distinct absent noHead⟩
    · intro a b written
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp written)
      exact fixed
  | r2TailHead first under adjacent _ =>
    have fixed := invariant_tail_then_head mag (arrows _ _ first) (heads _ _ under).1 adjacent
    refine ⟨?_, by simp [StableArrows]⟩
    intro a b written
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp written)
    exact ⟨fixed, .r2TailHead (arrows _ _ first) (heads _ _ under).1 adjacent⟩
  | r2HeadTail first under adjacent _ =>
    have fixed := invariant_head_then_tail mag (heads _ _ first).1 (arrows _ _ under) adjacent
    refine ⟨?_, by simp [StableArrows]⟩
    intro a b written
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp written)
    exact ⟨fixed, .r2HeadTail (heads _ _ first).1 (arrows _ _ under) adjacent⟩
  | @r3 u y v x left right distinct absent ux vx xy known _ _ =>
    have collider : UnshieldedCollider base u y v :=
      ⟨distinct, absent, (heads _ _ left).1 base mag same, (heads _ _ right).1 base mag same⟩
    have noncollider : ¬ (HeadInto base u x ∧ HeadInto base v x) :=
      fun follows => known.1 (fromR0 u x ⟨v, distinct, absent, follows⟩)
    have witness : OrientationRuleWitness base x y := .r3 collider ux vx xy noncollider
    have fixed : InvariantHead base x y := (fun member memberMAG equal => by
      have sounds := local_rule_derivation_is_sound mag
        (HeadDerivedFromLocalRules.fork collider ux vx xy (fun alt altMAG sameClass headsBoth =>
          noncollider (equivalent_MAG_preserves_unshielded altMAG mag (MarkovEquivalent.symm sameClass)
            ⟨distinct, fun edge => absent ((equivalent_same_skeleton mag altMAG sameClass u v).mpr edge),
              headsBoth⟩).2.2))
      exact sounds member memberMAG equal)
    refine ⟨?_, by simp [StableArrows]⟩
    intro a b written
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp written)
    exact ⟨fixed, witness⟩
  | r4Noncollider rule _ noCollider =>
    have invariant := to_invariant_antecedent heads arrows rule
    have common := invariant.common_path mag
    have fixed := invariant_discrimination_fixes_terminal_mark mag common
    have invTail := fixed.resolve_left (fun h => by
      apply noCollider
      have centerHead := h base mag same
      rcases centerHead with backward | spouse
      · have cause := invariant.lastParent base mag same
        rcases invariant.entersParent base mag same with yToP | pair
        · exact (mag.acyclic _ _ backward (.tail (.tail (.refl _) yToP) cause)).elim
        · exact ⟨.inr (pair.elim Or.inr Or.inl), .inl backward⟩
      · rcases invariant.entersParent base mag same with yToP | pair
        · exact ((mag.ancestral _ _ spouse).2 (.tail (.tail (.refl _) yToP)
            (invariant.lastParent base mag same))).elim
        · exact ⟨.inr (pair.elim Or.inr Or.inl), .inr spouse⟩)
    constructor
    · intro a b written
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp written)
      exact ⟨tail_is_head invTail, .r4Noncollider invariant noCollider⟩
    · intro a b written
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp written)
      exact invTail
  | @r4Collider s p c t prior rule _ collider =>
    have invariant := to_invariant_antecedent heads arrows rule
    have common := invariant.common_path mag
    have stable (member : Diagram V) (memberMAG : BaseMAG member) (eq : MarkovEquivalent base member) :
        TripleCollider member p c t :=
      (equivalent_MAGs_agree_on_discriminated mag memberMAG eq s p c t prior (common base mag same)
        (common member memberMAG eq)).mp collider
    have pHead : InvariantHead base p c := fun member memberMAG eq => (stable member memberMAG eq).1
    have tHead : InvariantHead base t c := fun member memberMAG eq => (stable member memberMAG eq).2
    have outT := invariant_head_then_tail mag invariant.entersParent invariant.lastParent invariant.finalAdjacency
    refine ⟨?_, by simp [StableArrows]⟩
    intro a b written
    simp only [List.mem_cons, List.not_mem_nil, or_false] at written
    rcases written with eq | eq | eq | eq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨pHead, .r4ColliderFromParent invariant collider⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨tHead, .r4ColliderFromTarget invariant collider⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨outT, .r4ColliderAtTarget invariant collider⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact heads _ _ rule.toParent

private theorem invariant_mark_witnesses (mag : BaseMAG base) {marks : Marks V}
    (run : OrientationRun base marks) :
    StableHeads base marks.heads ∧ StableArrows base marks.arrows ∧
      ∀ x y, (afterR0 base).heads x y → marks.heads x y := by
  induction run with
  | start =>
    refine ⟨?_, by simp [StableArrows, afterR0], ?_⟩
    · intro x y h
      obtain ⟨_, collider⟩ := h
      exact ⟨(unshielded_collider_heads_invariant mag collider).1, .r0 collider⟩
    · exact fun _ _ incl => incl
  | step _ choice ih =>
    have new := stable_outcome mag ih.1 ih.2.1 ih.2.2 choice
    exact ⟨fun x y mark => mark.elim (ih.1 x y) (new.1 x y),
      fun x y mark => mark.elim (ih.2.1 x y) (new.2 x y),
      fun x y collider => .inl (ih.2.2 x y collider)⟩

/-- Every mark recorded by a run is invariant, and all R0 marks persist. -/
theorem orientation_run_marks_sound (mag : BaseMAG base) {marks : Marks V}
    (run : OrientationRun base marks) :
    (∀ x y, marks.heads x y → InvariantHead base x y) ∧
    (∀ x y, marks.arrows x y → InvariantTail base x y) ∧
    ∀ x y, (afterR0 base).heads x y → marks.heads x y := by
  have checked := invariant_mark_witnesses mag run
  exact ⟨fun x y head => (checked.1 x y head).1, checked.2⟩

theorem orientation_run_arrowheads_have_rule_witnesses (mag : BaseMAG base) {marks : Marks V}
    (run : OrientationRun base marks) {x y : V} (marked : marks.heads x y) : OrientationRuleWitness base x y :=
  ((invariant_mark_witnesses mag run).1 _ _ marked).2

/-- Once the arrowhead-completeness claim is supplied for a valid raw
orientation run, every semantic invariant head has last-rule support. -/
theorem arrowhead_complete_orientation_run_supplies_support (mag : BaseMAG base) {marks : Marks V}
    (run : OrientationRun base marks)
    (complete : ∀ x y, InvariantHead base x y → marks.heads x y) :
    OrientationRulesSupportAllInvariantHeads base :=
  arrowhead_rule_witness_completeness_implies_supports mag
    (fun x y invariant => orientation_run_arrowheads_have_rule_witnesses mag run (complete x y invariant))

#print axioms orientation_run_arrowheads_have_rule_witnesses
#print axioms arrowhead_complete_orientation_run_supplies_support

end CtfLean.OrientationRuleRun
