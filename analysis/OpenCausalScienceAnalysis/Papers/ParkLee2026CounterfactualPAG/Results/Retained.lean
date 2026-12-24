import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Conflicts

/-!
# Sufficiency for any order of the retained circle buckets

The retained order need only respect possible parents inside T. A
separate global rank supplies orientation facts in the graph proof.
-/

namespace Mec.CtfMec.FactorId.Retained

open Mec Mec.QFac Mec.PMGVis LabLean.Bridge.MecCtf
open Mec.CtfMec.FactorId.Conflicts Mec.CtfMec.FactorId.Assignment
open CtfLean
open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LEGMarkSchedule LEGResponseRepresentation MAGMarkExtension ProjectionMConnection SCMMarkTransfer LEGRanking
open AridInducingPaths ClosestPathActivation
open LoyalMAGCompletion VerifiedLoyalMAGExistence FiniteExogenous
open PAGParallelPrefixPc PAGParallelPrefixCoverPaths PAGParallelPcActualPath
open PAGParallelSelectedPcSource PAGDistrictToMAGPc PAGUnnestedPrefixContexts
open PAGUnnestedCircleStep PAGRootedCompletion PAGSemanticCircleBuckets
open PAGParallelContextRatios (touches)
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open InvisibleMAGBow
open private shorten_walk relax_path_marks from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
open PAGUnnestedRetainedDiagram PAGUnnestedCircleInputs
open private loyal_projection_keeps_arrows_and_spouses equivalent_arrow_is_possible circle_source_pc_walk
  from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCircleInputs
open private district_walk balanced enumerated from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Assignment

variable {n : ℕ} {P : PMG n} {M0 : ADMG n} {T : Finset (Fin n)} {β : Fin n → ℕ}

/-- For a fixed partition into buckets, the retained ordering condition
is precisely the paper's arrowhead condition on the induced graph. -/
theorem order_iff_arrowheads (hP : IsPAG P M0)
    (same : ∀ x y, x ∈ T → y ∈ T →
      (bucketOf (diagram M0) x = bucketOf (diagram M0) y ↔ β x = β y)) :
    RetainedOrder (diagram M0) T β ↔
      ∀ a b, a ∈ T → b ∈ T → P.adj a b = true → β a < β b → P.m a b = some .arrow := by
  constructor
  · intro ord a b ha hb adj earlier
    apply (pag_arrow_iff hP a b).mpr
    by_contra missing
    have reverse := (pag_adj_iff hP b a).mp (pag_adj_symm hP adj)
    exact (Nat.not_le_of_lt earlier) (ord.before b a hb ha ⟨reverse,missing⟩)
  · intro arrows
    refine ⟨same,?_⟩
    intro x y hx hy edge
    have rev := pag_adj_symm hP ((pag_adj_iff hP x y).mpr edge.1)
    exact Nat.le_of_not_lt (fun e => edge.2 ((pag_arrow_iff hP y x).mp (arrows y x hy hx rev e)))

/-- The last edge cannot point backwards from a new vertex to a retained
earlier vertex. This uses no comparisons outside the prefix. -/
private theorem first_new (hP : IsPAG P M0) (ord : RetainedOrder (diagram M0) T β)
    {mag : Diagram (Fin n)} (valid : BaseMAG mag) (equiv : MarkovEquivalent (diagram M0) mag)
    (i : ℕ) {s t : Fin n} {a b : Bool} {middle : List (Fin n)}
    (path : ActualPcPath mag (· ∈ pre T β (i+1)) s a t b middle)
    (hs : s ∈ T) (sOld : β s < i) (tNew : β t = i) (ht : t ∈ pre T β (i+1)) :
    ∃ close, close ∈ pre T β (i+1) ∧ β close = i ∧
      ∃ inner, ActualPcPath mag (· ∈ pre T β (i+1)) s a close true inner := by
  have ref := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  induction path with
  | @single s a t b edge =>
    refine ⟨t,ht,tNew,[],.single ?_⟩
    rcases edge with pair | forward | ⟨_,backward⟩
    · exact .inl pair
    · exact .inr (.inl forward)
    · have reverse := equivalent_arrow_is_possible ref valid equiv backward.1
      have le := ord.before t s (Finset.mem_filter.mp ht).1 hs reverse
      omega
  | @prepend s a x t b rest edge stays suffix ih =>
    by_cases new : β x = i
    · exact ⟨x,stays,new,[],.single edge⟩
    · obtain ⟨inside,bound⟩ := Finset.mem_filter.mp stays
      obtain ⟨close,held,timed,interior,restPath⟩ := ih inside (by omega) tNew ht
      exact ⟨close,held,timed,x :: interior,.prepend edge stays restPath⟩

set_option maxHeartbeats 2200000 in
/-- Lemma 23(3) in the December 21 draft. The actual district determines
a pc path up to its first vertex of the new bucket. The global order is
only used for transferring the circle source on that path. -/
theorem retained_lemma73 (hP : IsPAG P M0) (ord : RetainedOrder (diagram M0) T β) :
    Lemma73 P M0 T β := by
  intro G hG mec i C hC meet z hz p hp equal earlier directed
  obtain ⟨t,ht⟩ := meet
  obtain ⟨htC,htB⟩ := Finset.mem_inter.mp ht
  have tNew := (Finset.mem_filter.mp htB).2
  have inT := ccomps_subset hC htC
  have inZ := (Finset.mem_filter.mp (ccomps_subset hC hz)).1
  have insideP : p ∈ pre T β (i+1) :=
    Finset.mem_filter.mpr ⟨hp, Nat.lt_succ_of_lt (equal.symm ▸ earlier)⟩
  have same := (ord.buckets p z hp inZ).mpr equal
  have zNeT : z ≠ t := by
    intro e
    subst t
    exact (Nat.ne_of_lt earlier) tNew
  have ref := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have finite := enumerated n
  have balance := balanced hP
  obtain ⟨selected,equiv⟩ := candidate_of_mec hP.1 mec
  obtain ⟨loyal,extended,witness,extension,spouses,arrows⟩ :=
    loyal_projection_keeps_arrows_and_spouses selected finite (compatibleWith_mag hG)
  let inside := (· ∈ pre T β (i+1))
  have sameSpouses : WithinSpouse extended inside = WithinSpouse (diagram G) inside := by
    funext x y
    unfold WithinSpouse Spouses
    rw [spouses]
  have connected := district_walk hG hC hz htC
  obtain ⟨_,_,_,path⟩ := actual_district_has_Mag_invisible_collider_path witness.mag extension
    (sameSpouses.symm ▸ connected) zNeT
  have loyalEquiv := MarkovEquivalent.trans equiv witness.equivalent
  obtain ⟨endpoint,insideEnd,newEnd,_,truncated⟩ := first_new hP ord witness.mag loyalEquiv i
    path inZ earlier tNew inT
  have apart : bucketOf (diagram M0) p ≠ bucketOf (diagram M0) endpoint := by
    intro joined
    have level := (ord.buckets p endpoint hp (Finset.mem_filter.mp insideEnd).1).mp joined
    omega
  have heads (x y : Fin n) (pair : Spouses loyal x y) :
      InvariantHead (diagram M0) x y ∧ InvariantHead (diagram M0) y x := by
    have first m valid eq := witness.invariant x y pair m valid (MarkovEquivalent.trans (MarkovEquivalent.symm equiv) eq)
    exact ⟨fun m valid eq => .inr (first m valid eq),
      fun m valid eq => .inr ((first m valid eq).elim Or.inr Or.inl)⟩
  have arrow : loyal.directed p z := by
    have step : extended.directed p z := arrows (show (diagram G).directed p z from directed)
    have ne : p ≠ z := fun eq => extension.acyclic step (eq ▸ .refl p)
    exact (extension.projects.directed p z).mp
      ⟨⟨false,true,[],.single ne (.inl ⟨rfl,rfl,step⟩)⟩,.tail (.refl p) step⟩
  obtain ⟨rank,_,order,_⟩ := exists_order hP
  obtain ⟨_,walk⟩ := circle_source_pc_walk ref finite balance witness.mag loyalEquiv heads
    rank order same apart arrow truncated
  have different : p ≠ endpoint := fun e => apart (congrArg (bucketOf (diagram M0)) e)
  obtain ⟨short,ready⟩ := shorten_walk walk different
  have plain : PcPath (diagram M0) inside p false endpoint false short :=
    relax_path_marks ready id (fun _ => rfl)
  have fresh : endpoint ∉ pre T β i := fun h => (Nat.ne_of_lt (Finset.mem_filter.mp h).2) newEnd
  exact (mem_Jset_iff hP T β i p).mpr
    ⟨endpoint,insideEnd,fresh,insideP,insideEnd,.inr ⟨short,plain⟩⟩

variable {X : Fin n → Type} [∀ i, Fintype (X i)] [∀ i, Inhabited (X i)]
  [∀ i, DecidableEq (X i)] {L : Type} {U : L → Type} [Fintype L] [DecidableEq L]
  [∀ l, Fintype (U l)]

/-- The two assignment checks imply the marginal formula in every
compatible positive model, including nonsingleton circle buckets. -/
theorem marginal_formula (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    (hpos : ∀ v, 0 < S.Q Finset.univ v) {T : Finset (Fin n)} {β : Fin n → ℕ}
    (order : RetainedOrder (diagram M0) T β) {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i}
    {k : ℕ} (hk : ∀ w ∈ T, β w < k)
    (one : Check1 P T β p t) (two : Check2 P T β p t v k) :
    ctfQ S P p t T = ∏ l ∈ Finset.range k,
      margSum (T \ pre T β (l + 1)) (v l) (S.Q T) /
      margSum (T \ pre T β l) (v l) (S.Q T) := by
  have forward {a b : Fin n} (ha : a ∈ T)
      (path : S.toMech.diag.AncAvoid (Finset.univ \ T) a b) :
      b ∈ T ∧ β a ≤ β b := by
    induction path with
    | refl => exact ⟨ha,le_rfl⟩
    | @tail x y _ step ih =>
      have hy : y ∈ T := by simpa using step.2
      have possible := S.toMech.possDir_of_mem_pa hP hc (S.toMech.diag_dir.mp step.1)
      exact ⟨hy,le_trans ih.2 (order.before x y ih.1 hy ((possible_iff hP x y).mp possible))⟩
  have ancestral : ∀ i, S.toMech.diag.AncestralIn T (pre T β i) := by
    intro i a ha b hb path
    exact Finset.mem_filter.mpr ⟨ha, lt_of_le_of_lt (forward ha path).2 (Finset.mem_filter.mp hb).2⟩
  have subset : ∀ i, pre T β i ⊆ T := fun i => Finset.filter_subset _ _
  rw [thm1_if hP S hc hpos hk one two (retained_lemma73 hP order)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← SCM.Q_marg_ancestral S rfl (subset (l + 1)) (ancestral (l + 1)),
    ← SCM.Q_marg_ancestral S rfl (subset l) (ancestral l)]

/-- Theorem 1, sufficiency conditional on identification of Q[T].
The two compatible models may have different root spaces and diagrams.
Only the ordinary kernel and the checked assignments must agree. -/
theorem identified_from_kernel {L' : Type} {U' : L' → Type}
    [Fintype L'] [DecidableEq L'] [∀ l, Fintype (U' l)]
    (hP : IsPAG P M0) (S : SCM n X L U) (S' : SCM n X L' U')
    (hc : S.toMech.CompatPAG M0) (hc' : S'.toMech.CompatPAG M0)
    (pos : ∀ a, 0 < S.Q Finset.univ a) (pos' : ∀ a, 0 < S'.Q Finset.univ a)
    {T : Finset (Fin n)} (same : S.Q T = S'.Q T) {β : Fin n → ℕ}
    (order : RetainedOrder (diagram M0) T β) {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i}
    {k : ℕ} (hk : ∀ w ∈ T, β w < k)
    (one : Check1 P T β p t) (two : Check2 P T β p t v k) :
    ctfQ S P p t T = ctfQ S' P p t T := by
  rw [marginal_formula hP S hc pos order hk one two,
    marginal_formula hP S' hc' pos' order hk one two, same]

#print axioms order_iff_arrowheads
#print axioms retained_lemma73
#print axioms marginal_formula
#print axioms identified_from_kernel

end Mec.CtfMec.FactorId.Retained
