import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.FactorId
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCircleInputs
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSemanticBucketOrder

/-!
# Assignment checks for ordered circle buckets

This downstream check links the two projects' graph representations.
The rank is constant on each circle component and increases on all
possible arrows between distinct components. No bound on bucket size
or requirement that every retained vertex have the same assignment
is used. The sufficiency result takes both assignment checks as input.
The names lemma71–lemma76 follow FactorId.Lemma73. The December 21
draft numbers the six parts as Lemma 23, Appendix F.7.
-/

namespace Mec.CtfMec.FactorId.Assignment

open Mec Mec.QFac Mec.PMGVis LabLean.Bridge.MecCtf
open CtfLean.BowDownward CtfLean.LatentProjection CtfLean.AridInducingPaths
open CtfLean.PAGParallelPrefixPc CtfLean.PAGParallelPrefixCoverPaths
open CtfLean.PAGRootedCompletion CtfLean.PAGSemanticCircleBuckets
open CtfLean.PAGUnnestedRetainedDiagram CtfLean.PAGUnnestedPrefixContexts
open CtfLean.PAGUnnestedCircleInputs CtfLean.PAGSemanticBucketOrder
open CtfLean.PAGSemanticLinearBucketOrder CtfLean.PAGActualBucketSimplicial
open CtfLean.PAGParallelBucketPcPaths CtfLean.PAGParallelPcBucketTransfer
open CtfLean.PAGParallelUniformVisibility CtfLean.PAGParallelSelectedPcSource
open CtfLean.PAGBucketReachability CtfLean.PAGParallelAncestry
open CtfLean.PAGStandardAugmentation CtfLean.PAGParallelOrientedRows
open CtfLean.MSeparation CtfLean.LoyalMAGCompletion CtfLean.InvariantMarkBalance
open CtfLean.P1FromOrientationSupport CtfLean.OrientationRuleSaturation
open CtfLean.SaturatedArrowheadCompleteness CtfLean.PAGUnnestedCircleStep
open private shorten_walk from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private directed_visible_source_moved_is_still_adjacent from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCircleStep

variable {n : ℕ} {P : PMG n} {M0 : ADMG n}

abbrev index {M : ADMG n} (rank : BucketRank (diagram M)) :=
  rank ∘ bucketOf (diagram M)

def Ordered {M : ADMG n} (rank : BucketRank (diagram M)) : Prop :=
  ∀ p x, possibleParent (diagram M) p x → bucketOf (diagram M) p ≠ bucketOf (diagram M) x →
    index rank p < index rank x

private theorem enumerated (n : ℕ) : CtfLean.FiniteExogenous.Enumerated (Fin n) :=
  ⟨List.finRange n, fun a => by simp⟩

private theorem balanced (hP : IsPAG P M0) : InvariantHeadBalance (diagram M0) := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  exact invariant_head_balance_of_orientation_support valid (enumerated n)
    (exhausted_arrowhead_completeness_supplies_orientation_support valid (enumerated n)
      (finite_MAG_exhausted_arrowhead_complete valid (enumerated n)))

private theorem uniform_heads (hP : IsPAG P M0) :
    UniformPcHead (diagram M0) (bucketOf (diagram M0)) := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have marks := semantic_buckets_have_exact_circle_adjacencies valid (balanced hP)
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid (enumerated n) (balanced hP)
  have spouses := semantic_buckets_have_uniform_external_spouses valid (enumerated n) (balanced hP)
  obtain ⟨_, standard, equiv⟩ := valid_standard_orientation_exists valid (enumerated n) (balanced hP)
  exact uniform_pc_heads_of_bucket_invariances valid marks incoming spouses
    (uniform_visibility_of_standard_completion valid marks incoming spouses standard equiv)

/-- The endpoint test and the possible-parent relation agree on a valid PAG. -/
theorem possible_iff (hP : IsPAG P M0) (p x : Fin n) :
    P.possDir p x = true ↔ possibleParent (diagram M0) p x := by
  unfold PMG.possDir
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨adj, noHead, _⟩
    exact ⟨(pag_adj_iff hP p x).mp adj, fun h => noHead ((pag_arrow_iff hP x p).mpr h)⟩
  · rintro ⟨adj, noHead⟩
    refine ⟨(pag_adj_iff hP p x).mpr adj, fun h => noHead ((pag_arrow_iff hP x p).mp h), ?_⟩
    intro tail
    have reverse := (pag_tail_iff hP x p).mp tail
    exact noHead (fun d valid equiv => .inl (reverse d valid equiv))

/-- A standard completion with the specified source really exists. -/
theorem source_completion (hP : IsPAG P M0) (s : Fin n) :
    ∃ circles, BaseMAG (completeWith (diagram M0) circles) ∧
      MarkovEquivalent (diagram M0) (completeWith (diagram M0) circles) ∧
      BucketOrientation (bucketOf (diagram M0)) (possibleParent (diagram M0))
        (completeWith (diagram M0) circles).directed (· = s) := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have marks := semantic_buckets_have_exact_circle_adjacencies valid (balanced hP)
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid (enumerated n) (balanced hP)
  obtain ⟨rank, order⟩ := actual_circle_buckets_have_topological_order (diagram M0) valid (enumerated n)
  obtain ⟨graph, standard, orientation⟩ := standard_orientations_of_bucket_marks valid
    (CtfLean.LEGSeedFromPAG.valid_circle_completion valid (enumerated n)) marks
    (actual_circle_buckets_have_two_simplicial_vertices valid (enumerated n)) rank order incoming
    (· = s) (singleton_one_per_bucket _ s)
  obtain ⟨circles, mag, equivalent, agrees⟩ := standard
  have same : graph.parent = (completeWith (diagram M0) circles).directed :=
    funext fun p => funext fun x => propext (agrees p x)
  exact ⟨circles, mag, equivalent, same ▸ orientation⟩

/-- Lemma 23(1). Visibility transfers to another possible parent in the
same bucket. The visible edge itself supplies the initial adjacency. -/
theorem lemma71 (hP : IsPAG P M0) {p q z : Fin n}
    (same : bucketOf (diagram M0) p = bucketOf (diagram M0) q)
    (outside : bucketOf (diagram M0) q ≠ bucketOf (diagram M0) z)
    (parent : P.possDir q z = true) (seen : Visible P p z) : Visible P q z := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have marks := semantic_buckets_have_exact_circle_adjacencies valid (balanced hP)
  have spouses := semantic_buckets_have_uniform_external_spouses valid (enumerated n) (balanced hP)
  obtain ⟨_, mag, equiv, orientation⟩ := source_completion hP q
  have arrow := orientation.outside q z z outside rfl ((possible_iff hP q z).mp parent)
  apply (pag_visible_iff hP q z).mpr
  by_contra hidden
  have inv := selected_pc_arrow_preserves_invisibility valid marks spouses mag equiv
    orientation (s := q) rfl arrow hidden
  exact directed_visible_source_moved_is_still_adjacent valid (enumerated n)
    (balanced hP) mag equiv same inv ((pag_visible_iff hP p z).mp seen)

/-- Lemma 23(2). The target of a visible edge may move within a bucket. -/
theorem lemma72 (hP : IsPAG P M0) {p x y : Fin n}
    (same : bucketOf (diagram M0) x = bucketOf (diagram M0) y) :
    Visible P p x ↔ Visible P p y := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have marks := semantic_buckets_have_exact_circle_adjacencies valid (balanced hP)
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid (enumerated n) (balanced hP)
  have spouses := semantic_buckets_have_uniform_external_spouses valid (enumerated n) (balanced hP)
  obtain ⟨_, mag, equiv⟩ := valid_standard_orientation_exists valid (enumerated n) (balanced hP)
  rw [pag_visible_iff hP, pag_visible_iff hP]
  exact ⟨visibility_transfers_to_same_bucket valid marks incoming spouses mag equiv same,
    visibility_transfers_to_same_bucket valid marks incoming spouses mag equiv same.symm⟩

/-- The graph order used for the prefix marginals follows from the bucket order. -/
theorem forward (hP : IsPAG P M0) {rank : BucketRank (diagram M0)} (order : Ordered rank)
    (a b : Fin n) (adj : P.adj a b = true) (earlier : index rank a < index rank b) :
    P.m a b = some .arrow := by
  apply (pag_arrow_iff hP a b).mpr
  by_contra missing
  have reverse := (pag_adj_iff hP b a).mp (pag_adj_symm hP adj)
  have apart : bucketOf (diagram M0) b ≠ bucketOf (diagram M0) a :=
    fun e => (Nat.ne_of_lt earlier) (congrArg rank e.symm)
  exact Nat.lt_asymm earlier (order b a ⟨reverse, missing⟩ apart)

private theorem pc_reverse {V : Type} {d : Diagram V} {inside : V → Prop} {u v : V}
    (h : PcRelated d inside u v) : PcRelated d inside v u := by
  have asWalk {x y : V} {a b : Bool} {l : List V} (path : PcPath d inside x a y b l) :
      PcWalk d inside x a y b l := by
    induction path with
    | single _ edge => exact .single edge
    | prepend _ _ _ edge held _ ih => exact .prepend edge held ih
  obtain ⟨hu, hv, rel⟩ := h
  by_cases eq : u = v
  · exact ⟨hv, hu, .inl eq.symm⟩
  obtain ⟨_, path⟩ := rel.resolve_left eq
  exact ⟨hv, hu, .inr (shorten_walk (asWalk path).reverse (Ne.symm eq))⟩

/-- The prefix cover uses pc paths starting at the requested vertex.
The assignment check stores the reverse orientation of the same paths. -/
theorem mem_Jset_iff (hP : IsPAG P M0) (T : Finset (Fin n)) (β : Fin n → ℕ)
    (i : ℕ) (x : Fin n) :
    x ∈ Jset P T β i ↔ prefixPcCover (diagram M0) T β i x := by
  simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, path⟩
    have now := bucket_subset_pre T β i hr
    have notOld : r ∉ pre T β i := by
      intro old
      exact (Nat.ne_of_lt (Finset.mem_filter.mp old).2) (Finset.mem_filter.mp hr).2
    exact ⟨r, now, notOld, pc_reverse (pcRelated_of_pcRel hP path)⟩
  · rintro ⟨r, now, notOld, path⟩
    change r ∈ pre T β (i + 1) at now
    change r ∉ pre T β i at notOld
    obtain ⟨inside, upper⟩ := Finset.mem_filter.mp now
    have lower : ¬ β r < i := fun h => notOld (Finset.mem_filter.mpr ⟨inside, h⟩)
    have atRank := Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.le_of_not_lt lower)
    exact ⟨r, Finset.mem_filter.mpr ⟨inside, atRank⟩, pcRel_of_pcRelated hP (pc_reverse path)⟩

private theorem district_walk {G : ADMG n} (hG : G.WF) {H C : Finset (Fin n)}
    (hC : C ∈ G.ccomps H) {x r : Fin n} (hx : x ∈ C) (hr : r ∈ C) :
    Ancestor (WithinSpouse (diagram G) (· ∈ H)) x r := by
  have hsym : ∀ a b, G.bi a b = G.bi b a := hG.2.2.1
  have hxH := ccomps_subset hC hx
  have reach : Mec.Reach G.bi (Finset.univ \ H) x r := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
    rw [← ccOf_eq_of_mem hsym hw hx] at hr
    exact reach_iff_mem_reachSet.mpr hr
  have lifted : ∀ y, Mec.Reach G.bi (Finset.univ \ H) x y →
      y ∈ H ∧ Ancestor (WithinSpouse (diagram G) (· ∈ H)) x y := by
    intro y h
    unfold Mec.Reach at h
    induction h with
    | refl => exact ⟨hxH, .refl x⟩
    | @tail a b _ step ih =>
      have hb : b ∈ H := by simpa using step.2
      exact ⟨hb, .tail ih.2 ⟨ih.1, hb, .inl step.1⟩⟩
  exact (lifted r reach).2

/-- Appendix Lemma 23(3) for any topological ordering of the original
circle components. A directed parent at the same rank has a circle
edge since a possible arrow between distinct buckets strictly increases rank. -/
theorem lemma73 (hP : IsPAG P M0) (T : Finset (Fin n)) {rank : BucketRank (diagram M0)}
    (order : Ordered rank) : Lemma73 P M0 T (index rank) := by
  intro G hG equiv i C hC meet z hz x hx same earlier direct
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have finite : CtfLean.FiniteExogenous.Enumerated (Fin n) := ⟨List.finRange n, fun a => by simp⟩
  obtain ⟨selected, eqv⟩ := candidate_of_mec hP.1 equiv
  have compatible := compatibleWith_mag hG
  have arrow : (diagram G).directed x z := direct
  have parent := actual_parent_is_possible valid selected eqv compatible arrow
  have circle : CircleEdge (diagram M0) x z := by
    refine ⟨parent.1, ?_, parent.2⟩
    intro head
    have apart : bucketOf (diagram M0) x ≠ bucketOf (diagram M0) z := by
      intro joined
      exact ((semantic_buckets_have_exact_circle_adjacencies valid (balanced hP) x z parent.1).mp joined).1 head
    exact (Nat.ne_of_lt (order x z parent apart)) same
  obtain ⟨r, hr⟩ := meet
  obtain ⟨hrC, hrB⟩ := Finset.mem_inter.mp hr
  have newR : r ∉ pre T (index rank) i := fun old =>
    (Nat.ne_of_lt (Finset.mem_filter.mp old).2) (Finset.mem_filter.mp hrB).2
  have inX : x ∈ pre T (index rank) (i + 1) :=
    Finset.mem_filter.mpr ⟨hx, Nat.lt_succ_of_lt (same.symm ▸ earlier)⟩
  apply (mem_Jset_iff hP T (index rank) i x).mpr
  exact circle_inputs_in_cover_of_finite_compatible_diagram valid finite selected eqv compatible
    T rank order (i + 1) i (Nat.lt_succ_self i) x z inX circle arrow
    ⟨ccomps_subset hC hz, r, ccomps_subset hC hrC, newR, district_walk hG hC hz hrC⟩

/-- Every valid PAG admits an order satisfying the graphical premise. -/
theorem exists_order (hP : IsPAG P M0) :
    ∃ rank : BucketRank (diagram M0), Function.Injective rank ∧ Ordered rank ∧
      ∀ T, Lemma73 P M0 T (index rank) := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  obtain ⟨rank, distinct, order⟩ := actual_circle_buckets_have_linear_topological_order valid (enumerated n)
  exact ⟨rank, distinct, order, fun T => lemma73 hP T order⟩

/-- Lemma 23(4). Two cover members from distinct buckets share a pc path. -/
theorem lemma74 (hP : IsPAG P M0) {T : Finset (Fin n)} {rank : BucketRank (diagram M0)}
    (distinct : Function.Injective rank) (order : Ordered rank) {i : ℕ} {s t : Fin n}
    (apart : bucketOf (diagram M0) s ≠ bucketOf (diagram M0) t)
    (left : s ∈ Jset P T (index rank) i) (right : t ∈ Jset P T (index rank) i) :
    PCRel P (pre T (index rank) (i + 1)) s t := by
  have ls := (mem_Jset_iff hP T (index rank) i s).mp left
  have rs := (mem_Jset_iff hP T (index rank) i t).mp right
  have le (p x : Fin n) (_ : p ∈ T) (_ : x ∈ T) (parent : possibleParent (diagram M0) p x) :
      index rank p ≤ index rank x := by
    by_cases same : bucketOf (diagram M0) p = bucketOf (diagram M0) x
    · exact le_of_eq (congrArg rank same)
    · exact le_of_lt (order p x parent same)
  have path := prefix_cover_conflicts_have_single_pc_path (uniform_heads hP) T (index rank) i
    (fun _ _ _ _ => ⟨congrArg rank, fun h => distinct h⟩) le apart ls rs
  exact pcRel_of_pcRelated hP
    ⟨ls.choose_spec.2.2.1, rs.choose_spec.2.2.1, .inr path⟩

/-- Lemma 23(5). The path stays in the induced set and visits each original
bucket at most once, including the endpoint buckets. -/
theorem lemma75 (hP : IsPAG P M0) {T : Finset (Fin n)} {s t : Fin n}
    (apart : bucketOf (diagram M0) s ≠ bucketOf (diagram M0) t) (pc : PCRel P T s t) :
    ∃ middle, BucketPcPath (diagram M0) (bucketOf (diagram M0)) (· ∈ T) s false t false middle ∧
      (∀ x ∈ pathVertices s t middle, x ∈ T) ∧
      OneSourcePerBucket (bucketOf (diagram M0)) (· ∈ pathVertices s t middle) := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have marks := semantic_buckets_have_exact_circle_adjacencies valid (balanced hP)
  obtain ⟨hs, ht, rel⟩ := pcRelated_of_pcRel hP pc
  obtain ⟨_, path⟩ := rel.resolve_left (fun eq => apart (congrArg _ eq))
  obtain ⟨middle, short⟩ := pc_path_has_distinct_bucket_representatives marks (uniform_heads hP) path apart
  exact ⟨middle, short, path_vertices_stay_in_scope short hs ht, path_selects_one_source_per_bucket short⟩

/-- Lemma 23(6) in the standard source orientation. The same MAG works
simultaneously for every deletion set and every reachable target. -/
theorem lemma76 (hP : IsPAG P M0) (s : Fin n) :
    ∃ M : ADMG n, MEC M0 M ∧
      (∀ x, bucketOf (diagram M0) x = bucketOf (diagram M0) s → M.dir x s ≠ true) ∧
      ∀ (keep : Fin n → Prop) (t : Fin n),
        ReachWithin (fun x y => P.possDir x y = true) keep s t →
        ReachWithin (fun x y => M.dir x y = true) keep s t := by
  obtain ⟨circles, mag, equiv, orientation⟩ := source_completion hP s
  let d := completeWith (diagram M0) circles
  refine ⟨ofDiagram d, mec_ofDiagram hP.1 mag equiv, ?_, ?_⟩
  · intro x same arrow
    exact orientation.chosenSource x s rfl same ((ofDiagram_dir d x s).mp arrow)
  · intro keep t route
    have possible : ReachWithin (possibleParent (diagram M0)) keep s t :=
      ⟨route.1, route.2.lift (fun ⦃x y⦄ edge => ⟨(possible_iff hP x y).mp edge.1, edge.2⟩)⟩
    have reached := selected_reachability orientation rfl possible
    exact ⟨reached.1, reached.2.lift (fun ⦃x y⦄ edge => ⟨(ofDiagram_dir d x y).mpr edge.1, edge.2⟩)⟩

/-- A walk in the shared graph library also checks its starting vertex.
Deletion sets in Lemma 23(6) exclude the designated source. -/
private theorem reach_iff {s t : Fin n} {D : Finset (Fin n)} (hs : s ∉ D)
    (r : Fin n → Fin n → Bool) :
    Mec.Reach r D s t ↔ ReachWithin (fun x y => r x y = true) (· ∉ D) s t := by
  constructor
  · intro route
    refine ⟨hs, ?_⟩
    unfold Mec.Reach at route
    induction route with
    | refl => exact .refl _
    | tail _ edge ih => exact .tail ih edge
  · rintro ⟨_, route⟩
    unfold Mec.Reach
    induction route with
    | refl => exact .refl
    | tail _ edge ih => exact .tail ih edge

/-- Lemma 23(6) for every compatible MAG with the standard orientation
conditions. The reverse implication uses membership in the PAG's class. -/
theorem lemma76_of_orientation (hP : IsPAG P M0) {s : Fin n} {M : ADMG n}
    (member : MEC M0 M)
    (orientation : BucketOrientation (bucketOf (diagram M0)) (possibleParent (diagram M0))
      (diagram M).directed (· = s)) (D : Finset (Fin n)) (hs : s ∉ D) (t : Fin n) :
    P.PossAnc D s t ↔ M.AncAvoid D s t := by
  refine ⟨fun path => ?_, fun path => hP.possAnc_of_ancAvoid member path⟩
  have route := (reach_iff (t := t) hs P.possDir).mp path
  have possible : ReachWithin (possibleParent (diagram M0)) (· ∉ D) s t :=
    ⟨route.1, route.2.lift (fun ⦃x y⦄ edge => ⟨(possible_iff hP x y).mp edge.1, edge.2⟩)⟩
  exact (reach_iff (t := t) hs M.dir).mpr (selected_reachability orientation rfl possible)

variable {X : Fin n → Type} [∀ i, Fintype (X i)] [∀ i, Inhabited (X i)]
  [∀ i, DecidableEq (X i)] {L : Type} {U : L → Type} [Fintype L] [DecidableEq L]
  [∀ l, Fintype (U l)]

/-- The two assignment checks imply the marginal formula in every
compatible positive model, including nonsingleton circle buckets. -/
theorem marginal_formula (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    (hpos : ∀ v, 0 < S.Q Finset.univ v) {T : Finset (Fin n)} {rank : BucketRank (diagram M0)}
    (order : Ordered rank) {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i}
    {k : ℕ} (hk : ∀ w ∈ T, index rank w < k)
    (one : Check1 P T (index rank) p t) (two : Check2 P T (index rank) p t v k) :
    ctfQ S P p t T = ∏ l ∈ Finset.range k,
      margSum (T \ pre T (index rank) (l + 1)) (v l) (S.Q T) /
      margSum (T \ pre T (index rank) l) (v l) (S.Q T) :=
  thm1_if_marg hP S hc hpos (forward hP order) hk one two (lemma73 hP T order)

/-- Theorem 1, sufficiency conditional on identification of Q[T].
The two compatible models may have different root spaces and diagrams.
Only the ordinary kernel and the checked assignments must agree. -/
theorem identified_from_kernel {L' : Type} {U' : L' → Type}
    [Fintype L'] [DecidableEq L'] [∀ l, Fintype (U' l)]
    (hP : IsPAG P M0) (S : SCM n X L U) (S' : SCM n X L' U')
    (hc : S.toMech.CompatPAG M0) (hc' : S'.toMech.CompatPAG M0)
    (pos : ∀ a, 0 < S.Q Finset.univ a) (pos' : ∀ a, 0 < S'.Q Finset.univ a)
    {T : Finset (Fin n)} (same : S.Q T = S'.Q T) {rank : BucketRank (diagram M0)}
    (order : Ordered rank) {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i}
    {k : ℕ} (hk : ∀ w ∈ T, index rank w < k)
    (one : Check1 P T (index rank) p t) (two : Check2 P T (index rank) p t v k) :
    ctfQ S P p t T = ctfQ S' P p t T := by
  rw [marginal_formula hP S hc pos order hk one two,
    marginal_formula hP S' hc' pos' order hk one two, same]

#print axioms forward
#print axioms mem_Jset_iff
#print axioms possible_iff
#print axioms source_completion
#print axioms lemma71
#print axioms lemma72
#print axioms lemma73
#print axioms lemma74
#print axioms lemma75
#print axioms lemma76
#print axioms lemma76_of_orientation
#print axioms exists_order
#print axioms marginal_formula
#print axioms identified_from_kernel

end Mec.CtfMec.FactorId.Assignment
