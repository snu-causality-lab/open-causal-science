import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixPc
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBowCompatibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextCounterpair

/-! The two-directed-endpoint case of the prefix context rejection
chooses one of two shorter paths. Either path needs only one bow. -/

namespace CtfLean.PAGParallelTwoEndpointShortening

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open PAGCoverMembers InvisibleMAGBow InvisibleMAGBowProjection InvisibleMAGBowCompatibility
open PAGParallelContextCounterpair PAGParallelOccurrences PAGParallelRepeatedRows
open PAGParallelAncestry PAGParallelNormalization PAGKnownDiagramWorlds
open LEGResponseRepresentation PAGStandardAugmentation IntrinsicSinks IntrinsicKernelPath
open Congruence NormalizedComponentAtoms CanonicalTermDAG WorldTerms

variable {V : Type} {mag : Diagram V}

/-- This shortcut uses original adjacency inherited by the actual MAG's
invisible edge: the treatment cannot witness its visibility. -/
theorem treatment_is_parent_of_first_inner_vertex (valid : BaseMAG mag)
    {treatment left inner : V} (different : treatment ≠ inner)
    (input : mag.directed treatment left) (first : InvisibleDirectedEdge mag left inner) :
    mag.directed treatment inner := by
  have inputDistinct : treatment ≠ left := by
    intro same
    subst left
    exact valid.acyclic treatment treatment input (.refl _)
  have adjacent :=
    first.2 treatment different false []
      (.single inputDistinct (.inl ⟨rfl, rfl, input⟩))
  have reaches : Ancestor mag.directed treatment inner :=
    .tail (.tail (.refl treatment) input) first.1
  rcases adjacent with directed | back | spouses
  · exact directed
  · exact (valid.acyclic inner treatment back reaches).elim
  · exact ((valid.ancestral treatment inner spouses).1 reaches).elim

abbrev bowedDiagram (mag : Diagram V) (source child : V) : Diagram V :=
  symmetricDiagram (addBows mag (BowAt source child))

private theorem keeps_spouse_path (mag : Diagram V) (active : V → Prop) (source child : V)
    {first last : V} (path : Walk (fun p x => active p ∧ active x ∧ Spouses mag p x) first last) :
    Walk (fun p x => active p ∧ active x ∧ Spouses (bowedDiagram mag source child) p x) first last := by
  apply path.lift
  intro p x h
  exact ⟨h.1, h.2.1, .inl (h.2.2.imp Or.inl Or.inl)⟩

/-- For unequal endpoint labels, either the first edge itself has
unequal treatment labels or the remainder still has unequal labels.
In both cases one invisible edge can be bowed, preserving the spouse
path already present in the MAG. -/
theorem two_directed_endpoints_need_one_bow {Level : Type} (valid : BaseMAG mag)
    (active : V → Prop) (level : V → Level)
    {treatment left first last right : V}
    (firstDistinct : treatment ≠ first)
    (leftActive : active left) (firstActive : active first)
    (lastActive : active last) (rightActive : active right)
    (leftInput : mag.directed treatment left) (rightInput : mag.directed treatment right)
    (firstInvisible : InvisibleDirectedEdge mag left first)
    (lastInvisible : InvisibleDirectedEdge mag right last)
    (spouses : Walk (fun p x => active p ∧ active x ∧ Spouses mag p x) first last)
    (different : level left ≠ level right) :
    ∃ a b bowSource bowChild,
      mag.directed treatment a ∧ mag.directed treatment b ∧ level a ≠ level b ∧
      InvisibleDirectedEdge mag bowSource bowChild ∧
      Walk (fun p x => active p ∧ active x ∧ Spouses (bowedDiagram mag bowSource bowChild) p x) a b := by
  classical
  have firstInput := treatment_is_parent_of_first_inner_vertex valid firstDistinct leftInput firstInvisible
  by_cases separate : level left ≠ level first
  · have bow := (invisible_arrow_has_compatible_bow valid firstInvisible).2.2
    exact ⟨left, first, left, first, leftInput, firstInput, separate, firstInvisible,
      .tail (.refl _) ⟨leftActive, firstActive, .inl bow⟩⟩
  · have same : level left = level first := Classical.byContradiction separate
    have bow := (invisible_arrow_has_compatible_bow valid lastInvisible).2.2
    have shortened := keeps_spouse_path mag active right last spouses
    exact ⟨first, right, right, last, firstInput, rightInput,
      fun equal => different (same.trans equal), lastInvisible,
      .tail shortened ⟨lastActive, rightActive, .inr bow⟩⟩

variable {Name : V → Type} [DecidableEq V] [Fintype V] [∀ v, Fintype (Name v)] {k : Nat}

set_option maxHeartbeats 1000000 in
/-- Transfer the shortened path to the original event. The endpoints'
labels come from actual retained rows in the selected orientation. -/
theorem two_directed_endpoints_give_original_counterpair (query : ParallelQuery Name k)
    {graph : WorldTerms.Graph V} {reference : Diagram V}
    (valid : BaseMAG mag) (equiv : MarkovEquivalent mag reference)
    (parents : graph.parent = mag.directed)
    (level : V → Name query.treatment)
    (rowLabels : ∀ x, HasNode (blockAtoms (originalAtoms (graph := graph) query) (fun _ => True)) x →
      ∀ edge : graph.parent query.treatment x, HasTreatmentRow query edge (level x))
    {left first last right : V}
    (firstDistinct : query.treatment ≠ first)
    (leftInput : mag.directed query.treatment left) (rightInput : mag.directed query.treatment right)
    (firstInvisible : InvisibleDirectedEdge mag left first)
    (lastInvisible : InvisibleDirectedEdge mag right last)
    (leftActive : ReachWithin graph.parent (· ≠ query.treatment) left query.outcome)
    (firstActive : ReachWithin graph.parent (· ≠ query.treatment) first query.outcome)
    (lastActive : ReachWithin graph.parent (· ≠ query.treatment) last query.outcome)
    (rightActive : ReachWithin graph.parent (· ≠ query.treatment) right query.outcome)
    (spouses : Walk (fun p x => ReachWithin graph.parent (· ≠ query.treatment) p query.outcome ∧
      ReachWithin graph.parent (· ≠ query.treatment) x query.outcome ∧ Spouses mag p x) first last)
    (different : level left ≠ level right) :
    ∃ bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  let active : V → Prop := HasNode (blockAtoms (originalAtoms (graph := graph) query) (fun _ => True))
  obtain ⟨a, b, s, c, inputA, inputB, unequal, invisible, connection⟩ :=
    two_directed_endpoints_need_one_bow valid
      (fun x => ReachWithin graph.parent (· ≠ query.treatment) x query.outcome) level
      firstDistinct leftActive firstActive lastActive rightActive leftInput rightInput
      firstInvisible lastInvisible spouses different
  let extended := bowedDiagram mag s c
  have compatible : CompatibleWith mag extended := (invisible_arrow_has_compatible_bow valid invisible).1
  have shapes : (⟨graph.parent, extended.bidirected⟩ : Diagram V) = extended := by
    rw [parents]
    rfl
  have member : DiagramInClass reference graph extended.bidirected :=
    ⟨mag, valid, equiv, shapes.symm ▸ compatible⟩
  have toA : graph.parent query.treatment a := parents.symm ▸ inputA
  have toB : graph.parent query.treatment b := parents.symm ▸ inputB
  have starting {x y : V}
      (path : Walk (fun p q => ReachWithin graph.parent (· ≠ query.treatment) p query.outcome ∧
        ReachWithin graph.parent (· ≠ query.treatment) q query.outcome ∧ Spouses extended p q) x y) :
      x ≠ y → active x ∧ active y := by
    induction path with
    | refl => exact fun distinct => (distinct rfl).elim
    | @tail middle y previous step ih =>
      intro _
      have start : active x := by
        by_cases equal : x = middle
        · subst middle
          exact (normalized_nodes_iff_ancestry query x).mpr step.1
        · exact (ih equal).1
      exact ⟨start, (normalized_nodes_iff_ancestry query y).mpr step.2.1⟩
  have distinct : a ≠ b := fun same => unequal (congrArg level same)
  have retained := starting connection distinct
  have connected : Walk (biEdge (ambient graph extended.bidirected) active) a b := by
    apply connection.lift
    intro x y edge
    exact ⟨(normalized_nodes_iff_ancestry query x).mpr edge.1,
      (normalized_nodes_iff_ancestry query y).mpr edge.2.1, edge.2.2⟩
  exact ⟨extended.bidirected, member,
    two_distinct_labels_in_actual_district_give_original_counterpair query compatible.symmetric
      compatible.irreflexive toA toB unequal (rowLabels a retained.1 toA) (rowLabels b retained.2 toB)
      connected⟩

#print axioms treatment_is_parent_of_first_inner_vertex
#print axioms two_directed_endpoints_need_one_bow
#print axioms two_directed_endpoints_give_original_counterpair

end CtfLean.PAGParallelTwoEndpointShortening
