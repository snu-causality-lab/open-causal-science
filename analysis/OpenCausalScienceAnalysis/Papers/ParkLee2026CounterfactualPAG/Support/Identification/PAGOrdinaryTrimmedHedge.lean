import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelHedgeTransfer
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGStandardAugmentation
import Mathlib.Data.Finset.Max

/-! From the data of Jaber et al. (2019), Lemma 3 and Theorem 4,
obtain the exact finite actual forests consumed by the original
parallel-query nonidentification proof. -/

namespace CtfLean.PAGOrdinaryTrimmedHedge

open WorldTerms IntrinsicSinks IntrinsicKernelPath PAGParallelAncestry PAGBucketReachability
open PAGParallelHedgeTransfer PAGStandardAugmentation PAGKnownDiagramWorlds

variable {V : Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

private theorem spouse_walk_mono {small large : V → Prop} {x y : V}
    (incl : ∀ z, small z → large z) (route : Walk (biEdge (ambient graph bidirected) small) x y) :
    Walk (biEdge (ambient graph bidirected) large) x y :=
  route.lift (fun ⦃_ _⦄ edge => ⟨incl _ edge.1, incl _ edge.2.1, edge.2.2⟩)

private theorem spouse_walk_reverse {keep : V → Prop} {x y : V}
    (route : Walk (biEdge (ambient graph bidirected) keep) x y) :
    Walk (biEdge (ambient graph bidirected) keep) y x :=
  route.reverse (fun {_ _} edge => ⟨edge.2.1, edge.1, edge.2.2.elim Or.inr Or.inl⟩)

variable [Fintype V]

private theorem outer_reaches_inner {inner outer : V → Prop}
    (outwardChild : ∀ x, outer x → ¬ inner x →
      ∃ child, outer child ∧ graph.parent x child ∧ Walk (biEdge (ambient graph bidirected) outer) x child)
    {x : V} (present : outer x) :
    ∃ y, inner y ∧ ReachWithin graph.parent outer x y ∧ Walk (biEdge (ambient graph bidirected) outer) x y := by
  classical
  let pool := Finset.univ.filter (fun y => ReachWithin graph.parent outer x y ∧
    Walk (biEdge (ambient graph bidirected) outer) x y)
  have occupied : pool.Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachWithin.refl present, .refl _⟩⟩
  obtain ⟨maximal, member, upper⟩ := Finset.exists_max_image pool graph.rank occupied
  have ⟨_, directed, amb⟩ := Finset.mem_filter.mp member
  have inInner : inner maximal := by
    apply Classical.byContradiction
    intro outside
    obtain ⟨child, stays, points, spouses⟩ := outwardChild maximal directed.target outside
    have inPool : child ∈ pool :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, directed.tail points stays, amb.trans spouses⟩
    exact Nat.not_lt_of_ge (upper child inPool) (graph.parentBefore points)
  exact ⟨maximal, inInner, directed, amb⟩

private theorem inner_reaches_its_sink {inner : V → Prop} {x : V} (present : inner x) :
    ∃ y, (inner y ∧ ∀ z, inner z → ¬ graph.parent y z) ∧ ReachWithin graph.parent inner x y := by
  classical
  let pool := Finset.univ.filter (fun y => ReachWithin graph.parent inner x y)
  have occupied : pool.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachWithin.refl present⟩⟩
  obtain ⟨y, member, upper⟩ := Finset.exists_max_image pool graph.rank occupied
  have directed := (Finset.mem_filter.mp member).2
  refine ⟨y, ⟨directed.target, ?_⟩, directed⟩
  intro next keeps edge
  have inPool : next ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, directed.tail edge keeps⟩
  exact Nat.not_lt_of_ge (upper next inPool) (graph.parentBefore edge)

/-- The two trimmed subsets from the ordinary failure construction
carry an inner and outer rooted hedge on the same marked graph.
There is no need to construct a subgraph with only one child per node:
the directed routes to the roots are enough for intrinsic failure. -/
theorem trimmed_IDP_failure_supplies_hedge {inner outer : V → Prop}
    (someOuter : ∃ x, outer x)
    (insideOutside : ∀ x, inner x → outer x)
    (insideSpouses : ∀ x y, inner x → inner y → Walk (biEdge (ambient graph bidirected) inner) x y)
    (outwardChild : ∀ x, outer x → ¬ inner x →
      ∃ child, outer child ∧ graph.parent x child ∧ Walk (biEdge (ambient graph bidirected) outer) x child) :
    ∃ roots, HedgeForests (ambient graph bidirected) inner outer roots := by
  let roots := fun y => inner y ∧ ∀ z, inner z → ¬ graph.parent y z
  obtain ⟨x, stays⟩ := someOuter
  obtain ⟨innerNode, inInner, _, _⟩ := outer_reaches_inner outwardChild stays
  obtain ⟨root, isRoot, _⟩ := inner_reaches_its_sink (graph := graph) inInner
  refine ⟨roots, ⟨root, isRoot⟩, fun _ h => h.1, insideOutside, ?_, insideSpouses, ?_⟩
  · intro x inOuter
    obtain ⟨innerNode, inInner, inward, _⟩ := outer_reaches_inner outwardChild inOuter
    obtain ⟨root, isRoot, intoRoot⟩ := inner_reaches_its_sink (graph := graph) inInner
    exact ⟨root, isRoot, inward.trans (intoRoot.weaken insideOutside)⟩
  · intro x y outerX outerY
    obtain ⟨inX, innerX, _, spouseX⟩ := outer_reaches_inner outwardChild outerX
    obtain ⟨inY, innerY, _, spouseY⟩ := outer_reaches_inner outwardChild outerY
    exact spouseX.trans ((spouse_walk_mono insideOutside (insideSpouses inX inY innerX innerY)).trans
      (spouse_walk_reverse spouseY))

variable [DecidableEq V] {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat} {Bucket : Type}
variable {reference : BowDownward.Diagram V} {bucket : V → Bucket}
variable {possible : V → V → Prop} {selected : V → Prop}

set_option maxHeartbeats 1000000 in
theorem trimmed_ordinary_failure_gives_original_parallel_counterpair (query : ParallelQuery Name k)
    (orientation : BucketOrientation bucket possible graph.parent selected)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (member : DiagramInClass reference graph bidirected)
    {target inner outer : V → Prop}
    (names : ∀ x, target x ↔ ReachWithin possible (· ≠ query.treatment) x query.outcome)
    (innerSelected : ∀ x, inner x → selected x)
    (innerTarget : ∀ x, inner x → target x)
    (outerIntervened : ∃ x, outer x ∧ ¬ target x)
    (insideOutside : ∀ x, inner x → outer x)
    (insideSpouses : ∀ x y, inner x → inner y → Walk (biEdge (ambient graph bidirected) inner) x y)
    (outwardChild : ∀ x, outer x → ¬ inner x →
      ∃ child, outer child ∧ graph.parent x child ∧ Walk (biEdge (ambient graph bidirected) outer) x child) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  obtain ⟨_, _, _, compatible⟩ := member
  obtain ⟨roots, hedge⟩ := trimmed_IDP_failure_supplies_hedge
    ⟨_, outerIntervened.choose_spec.1⟩ insideOutside insideSpouses outwardChild
  have boundary : ∃ x, outer x ∧ ¬ ReachWithin possible (· ≠ query.treatment) x query.outcome := by
    obtain ⟨x, outside, intervenes⟩ := outerIntervened
    exact ⟨x, outside, fun reaches => intervenes ((names x).mpr reaches)⟩
  exact ordinary_failure_hedge_transfers_to_original_parallel_event query orientation restricts
    compatible.symmetric compatible.irreflexive hedge innerSelected
    (fun x inside => (names x).mp (innerTarget x inside)) boundary

#print axioms trimmed_IDP_failure_supplies_hedge
#print axioms trimmed_ordinary_failure_gives_original_parallel_counterpair

end CtfLean.PAGOrdinaryTrimmedHedge
