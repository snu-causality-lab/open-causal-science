import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGActualDistrictPcCover
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGSeedFromPAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.VerifiedLoyalMAGExistence

/-! The semantic circle buckets are the equivalence classes of
circle-only walks. Their adjacency, incoming head, and spouse
invariances follow from already checked PAG orientation completeness. -/

namespace CtfLean.PAGSemanticCircleBuckets

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection LEGMarkSchedule LEGMarkEquivalence
open LoyalMAGCompletion LoyalHeadSaturatedPaths InvariantMarkBalance CircleComponentOrientation
open SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open FiniteExogenous VerifiedLoyalMAGExistence IntrinsicSinks
open PAGRootedCompletion PAGStandardAugmentation PAGActualDistrictPcCover PAGParallelPrefixPc
open PAGParallelActiveRoutes SelectedBucketInvisibleArrow

variable {V : Type} {reference : Diagram V}

private theorem adjacency_flip {x y : V} (edge : GraphAdj reference x y) : GraphAdj reference y x := by
  rcases edge with forward | backward | spouse
  · exact .inr (.inl forward)
  · exact .inl backward
  · exact .inr (.inr (spouse.elim Or.inr Or.inl))

private theorem adjacency_distinct (valid : BaseMAG reference) {x y : V} (edge : GraphAdj reference x y) :
    x ≠ y := by
  intro equal
  subst y
  rcases edge with forward | backward | spouse
  · exact valid.acyclic x x forward (.refl x)
  · exact valid.acyclic x x backward (.refl x)
  · exact (valid.ancestral x x spouse).1 (.refl x)

private def CircleAdj (reference : Diagram V) (p x : V) : Prop :=
  GraphAdj reference p x ∧ CirclePair reference p x

private theorem circle_edge_reverse {p x : V} (edge : CircleAdj reference p x) : CircleAdj reference x p :=
  ⟨adjacency_flip edge.1, edge.2.2, edge.2.1⟩

def circleSetoid (reference : Diagram V) : Setoid V where
  r := Walk (CircleAdj reference)
  iseqv :=
    ⟨fun x => .refl x, fun route => route.reverse (fun {_ _} step => circle_edge_reverse step),
      fun left right => left.trans right⟩

abbrev bucketOf (reference : Diagram V) : V → Quotient (circleSetoid reference) :=
  Quotient.mk (circleSetoid reference)

private theorem origin_head_has_adjacency (valid : BaseMAG reference) {p x : V}
    (head : InvariantHead reference p x) : GraphAdj reference p x := by
  exact (head reference valid (fun _ _ _ _ _ _ => Iff.rfl)).elim Or.inl (fun pair => .inr (.inr pair))

private theorem circle_at_from_pair {p x : V} (circle : CirclePair reference p x) : CircleAt reference p x :=
  ⟨circle.2, fun directed => circle.1 (fun candidate valid e => .inl (directed candidate valid e))⟩

private theorem head_follows_circle_walk (valid : BaseMAG reference) (balance : InvariantHeadBalance reference)
    {source start last : V} (head : InvariantHead reference source start)
    (route : Walk (CircleAdj reference) start last) :
    source ≠ last ∧ InvariantHead reference source last := by
  induction route with
  | refl => exact ⟨adjacency_distinct valid (origin_head_has_adjacency valid head), head⟩
  | @tail prev next _ circle ih =>
    have distinct : source ≠ next := by
      intro equal
      subst next
      exact circle.2.2 ih.2
    exact ⟨distinct, balance source prev next ih.1 (adjacency_distinct valid circle.1) distinct
      ih.2 (circle_at_from_pair circle.2) circle.1⟩

theorem semantic_buckets_have_exact_circle_adjacencies (valid : BaseMAG reference)
    (balance : InvariantHeadBalance reference) : BucketMarks reference (bucketOf reference) := by
  intro x y adjacent
  constructor
  · intro same
    have route : Walk (CircleAdj reference) x y := Quotient.exact same
    exact ⟨fun head => (head_follows_circle_walk valid balance head
        (route.reverse (fun {_ _} edge => circle_edge_reverse edge))).1 rfl,
      fun head => (head_follows_circle_walk valid balance head route).1 rfl⟩
  · intro noHeads
    exact Quotient.sound (show Walk (CircleAdj reference) x y from .tail (.refl x) ⟨adjacent, noHeads⟩)

private theorem actual_both_heads_are_spouses {g : Diagram V} (valid : BaseMAG g) {p x : V}
    (one : HeadInto g p x) (other : HeadInto g x p) : Spouses g p x := by
  rcases one with arrow | pair
  · rcases other with reverse | spouse
    · exact (valid.acyclic p x arrow (.tail (.refl _) reverse)).elim
    · exact ((valid.ancestral x p spouse).2 (.tail (.refl _) arrow)).elim
  · exact pair

private theorem invariant_spouses_cross_circle_edge (valid : BaseMAG reference) (finite : Enumerated V)
    (balance : InvariantHeadBalance reference) {outside old new : V}
    (circle : CircleAdj reference old new)
    (heads : InvariantHead reference outside old ∧ InvariantHead reference old outside) :
    InvariantHead reference outside new ∧ InvariantHead reference new outside := by
  classical
  have route : Walk (CircleAdj reference) old new := .tail (.refl old) circle
  have intoNew := (head_follows_circle_walk valid balance heads.1 route).2
  refine ⟨intoNew, ?_⟩
  apply Classical.byContradiction
  intro absent
  obtain ⟨candidate, oldValid, relative, outOfNew⟩ := circle_can_be_tail valid (adjacency_flip circle.1)
    (circle_at_from_pair ⟨circle.2.2, circle.2.1⟩)
  obtain ⟨loyal, witness⟩ := finite_MAG_has_loyal_equivalent oldValid finite
  have classLoyal := MarkovEquivalent.trans relative witness.equivalent
  have toOld : loyal.directed new old := witness.loyal outOfNew
  have toNew : loyal.directed outside new := by
    rcases intoNew loyal witness.mag classLoyal with arrow | paired
    · exact arrow
    · exfalso
      apply absent
      intro actual actualMAG same
      have fromLoyal := witness.invariant outside new paired actual actualMAG
        (MarkovEquivalent.trans (MarkovEquivalent.symm relative) same)
      exact .inr (fromLoyal.elim Or.inr Or.inl)
  have oldSpouse := actual_both_heads_are_spouses witness.mag
    (heads.1 loyal witness.mag classLoyal) (heads.2 loyal witness.mag classLoyal)
  exact (witness.mag.ancestral outside old oldSpouse).1 (.tail (.tail (.refl _) toNew) toOld)

private theorem invariant_spouses_cross_circle_walk (valid : BaseMAG reference) (finite : Enumerated V)
    (balance : InvariantHeadBalance reference) {outside old new : V}
    (route : Walk (CircleAdj reference) old new)
    (heads : InvariantHead reference outside old ∧ InvariantHead reference old outside) :
    InvariantHead reference outside new ∧ InvariantHead reference new outside := by
  induction route with
  | refl => exact heads
  | tail _ circle ih => exact invariant_spouses_cross_circle_edge valid finite balance circle ih

theorem semantic_buckets_have_uniform_external_spouses (valid : BaseMAG reference) (finite : Enumerated V)
    (balance : InvariantHeadBalance reference) :
    UniformOutsideSpouses (bucketOf reference) (headSaturated reference) := by
  intro p x y _ same observed
  have heads : InvariantHead reference p x ∧ InvariantHead reference x p :=
    observed.elim And.right (fun reverse => ⟨reverse.2.2, reverse.2.1⟩)
  have route : Walk (CircleAdj reference) x y := Quotient.exact same
  have retargeted := invariant_spouses_cross_circle_walk valid finite balance route heads
  exact .inl ⟨origin_head_has_adjacency valid retargeted.1, retargeted⟩

theorem semantic_buckets_have_uniform_external_possible_parents (valid : BaseMAG reference)
    (finite : Enumerated V) (balance : InvariantHeadBalance reference) :
    UniformIncoming (bucketOf reference) (possibleParent reference) := by
  intro p x y outside same possible
  have intoX : InvariantHead reference p x := by
    apply Classical.byContradiction
    intro absent
    exact outside ((semantic_buckets_have_exact_circle_adjacencies valid balance p x possible.1).mpr
      ⟨absent, possible.2⟩)
  have route : Walk (CircleAdj reference) x y := Quotient.exact same
  have intoY := (head_follows_circle_walk valid balance intoX route).2
  refine ⟨origin_head_has_adjacency valid intoY, ?_⟩
  intro reverse
  exact possible.2 (invariant_spouses_cross_circle_walk valid finite balance
    (route.reverse (fun {_ _} step => circle_edge_reverse step)) ⟨intoY, reverse⟩).2

private theorem valid_standard_orientation_exists (valid : BaseMAG reference) (finite : Enumerated V)
    (balance : InvariantHeadBalance reference) :
    ∃ circles, BaseMAG (completeWith reference circles) ∧ MarkovEquivalent reference (completeWith reference circles) := by
  have acyclic : Acyclic (circleSubdiagram reference) := by
    intro p x arrow backward
    exact valid.acyclic p x arrow.1
      (ancestor_mono (r := (circleSubdiagram reference).directed) (fun {_ _} e => e.1) backward)
  have ancestral (p x : V) (spouses : Spouses (circleSubdiagram reference) p x) :
      ¬ Ancestor (circleSubdiagram reference).directed p x ∧
      ¬ Ancestor (circleSubdiagram reference).directed x p := by
    have old := valid.ancestral p x (spouses.imp And.left And.left)
    exact ⟨fun f => old.1 (ancestor_mono (r := (circleSubdiagram reference).directed) (fun {_ _} e => e.1) f),
      fun r => old.2 (ancestor_mono (r := (circleSubdiagram reference).directed) (fun {_ _} e => e.1) r)⟩
  obtain ⟨circles, oriented, pure, skeleton, _, noCollider⟩ :=
    collider_free_DAG_extension finite (circleSubdiagram reference) acyclic ancestral
      (circle_collider_free_of_balance valid balance)
  exact ⟨circles, LEGSeedFromPAG.valid_circle_completion valid finite circles oriented pure skeleton noCollider⟩

/-- Proposition 1 of Jaber et al. (2019), p. 2984, with the original
visibility convention. The induced cover is quantified over all
compatible diagrams and all retained subsets of the finite PAG. -/
theorem finite_actual_class_districts_in_original_pc (valid : BaseMAG reference) (finite : Enumerated V) :
    DistrictsInPc reference := by
  have balance := invariant_head_balance_of_orientation_support valid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support valid finite
      (finite_MAG_exhausted_arrowhead_complete valid finite))
  obtain ⟨_, standard, equiv⟩ := valid_standard_orientation_exists valid finite balance
  exact actual_districts_in_original_pc_of_bucket_marks valid finite
    (semantic_buckets_have_exact_circle_adjacencies valid balance)
    (semantic_buckets_have_uniform_external_possible_parents valid finite balance)
    (semantic_buckets_have_uniform_external_spouses valid finite balance) standard equiv

#print axioms semantic_buckets_have_exact_circle_adjacencies
#print axioms semantic_buckets_have_uniform_external_spouses
#print axioms semantic_buckets_have_uniform_external_possible_parents
#print axioms finite_actual_class_districts_in_original_pc

end CtfLean.PAGSemanticCircleBuckets
