import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcActualPath
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelTwoEndpointShortening
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRetainedContextRows

/-! All endpoint shapes of an actual prefix pc path give the original
event counterpair, retaining the chosen orientation. -/

namespace CtfLean.PAGParallelPcConflict

open BowDownward LatentProjection MSeparation InvisibleMAGBow InvisibleMAGBowCompatibility
open InvisibleMAGBowProjection MaximalProjectionCompletion LEGResponseRepresentation PAGCoverMembers
open MAGMarkExtension FiniteProjectionCover
open PAGStandardAugmentation PAGParallelPcActualPath PAGParallelTwoEndpointShortening PAGParallelSelectedPcSource
open PAGParallelContextCounterpair PAGParallelOccurrences PAGParallelRepeatedRows
open PAGParallelAncestry PAGParallelNormalization PAGKnownDiagramWorlds
open IntrinsicSinks IntrinsicKernelPath WorldTerms NormalizedComponentAtoms CanonicalTermDAG

variable {V : Type} {mag : Diagram V}

abbrev ActiveSpouses (mag : Diagram V) (active : V → Prop) (p x : V) : Prop :=
  active p ∧ active x ∧ Spouses mag p x

private theorem internal_spouse_chain {active : V → Prop} {first right : V}
    {atFirst atRight : Bool} {middle : List V}
    (path : ActualPcPath mag active first atFirst right atRight middle) (start : active first)
    (firstHead : atFirst = true) (rightFree : atRight = false) :
    ∃ last, active last ∧ Walk (ActiveSpouses mag active) first last ∧
      (Spouses mag last right ∨ InvisibleDirectedEdge mag right last) := by
  induction path with
  | single edge =>
    refine ⟨_, start, .refl _, ?_⟩
    rcases edge with pair | ⟨bad, _⟩ | ⟨_, reverse⟩
    · exact .inl pair
    · exact (Bool.noConfusion (firstHead.symm.trans bad))
    · exact .inr reverse
  | prepend edge admitted _ ih =>
    obtain ⟨last, kept, chain, ending⟩ := ih admitted rfl rightFree
    have spouse := edge.resolve_right (fun h => h.elim
      (fun f => Bool.noConfusion (firstHead.symm.trans f.1))
      (fun b => Bool.noConfusion b.1))
    exact ⟨last, kept, (Walk.tail (.refl _) ⟨start, admitted, spouse⟩).trans chain, ending⟩

private theorem symmetric_original_is_compatible (valid : BaseMAG mag) :
    CompatibleWith mag (symmetricDiagram mag) := by
  have identical : ProjectsTo mag mag :=
    ⟨fun p x => (dagProjectedAdj_iff mag p x).symm.trans (base_dag_adj_iff valid p x),
      fun p x => (dagProjectedDirected_iff mag p x).symm.trans (base_dag_directed_iff valid p x),
      fun p x => (dagProjectedBidirected_iff mag p x).symm.trans (base_dag_bidirected_iff valid p x)⟩
  exact symmetricDiagram_compatible (fun p x edge => valid.acyclic p x edge)
    (fun x pair => (valid.ancestral x x pair).1 (.refl x)) identical

private theorem lift_active_spouse_path {actual : Diagram V} {active : V → Prop}
    (includes : Includes mag actual) {s t : V} (route : Walk (ActiveSpouses mag active) s t) :
    Walk (ActiveSpouses actual active) s t := by
  apply route.lift
  intro p x edge
  exact ⟨edge.1, edge.2.1, edge.2.2.imp (fun e => includes.2 e) (fun e => includes.2 e)⟩

variable {Name : V → Type} [DecidableEq V] [Fintype V] [∀ v, Fintype (Name v)] {k : Nat}
variable {graph : WorldTerms.Graph V} {reference : Diagram V}
variable (query : ParallelQuery Name k)

local notation "Active" => fun x => ReachWithin graph.parent (· ≠ query.treatment) x query.outcome
local notation "Normal" => blockAtoms (originalAtoms (graph := graph) query) (fun _ => True)

private theorem conflict_from_active_spouse_path {actual : Diagram V}
    (valid : BaseMAG mag) (equiv : MarkovEquivalent mag reference)
    (compatible : CompatibleWith mag actual) (direct : graph.parent = actual.directed)
    (level : V → Name query.treatment)
    (labels : ∀ x, HasNode Normal x → ∀ edge : graph.parent query.treatment x, HasTreatmentRow query edge (level x))
    {s t : V} (leftArrow : graph.parent query.treatment s) (rightArrow : graph.parent query.treatment t)
    (leftActive : Active s) (rightActive : Active t)
    (different : level s ≠ level t) (path : Walk (ActiveSpouses actual Active) s t) :
    ∃ bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have shape : (⟨graph.parent, actual.bidirected⟩ : Diagram V) = actual := by
    rw [direct]
  have member : DiagramInClass reference graph actual.bidirected := ⟨mag, valid, equiv, shape.symm ▸ compatible⟩
  have left := (normalized_nodes_iff_ancestry query s).mpr leftActive
  have right := (normalized_nodes_iff_ancestry query t).mpr rightActive
  have scopes : Walk (biEdge (ambient graph actual.bidirected) (HasNode Normal)) s t := by
    apply path.lift
    intro p x edge
    exact ⟨(normalized_nodes_iff_ancestry query p).mpr edge.1,
      (normalized_nodes_iff_ancestry query x).mpr edge.2.1, edge.2.2⟩
  exact ⟨actual.bidirected, member, two_distinct_labels_in_actual_district_give_original_counterpair query
    compatible.symmetric compatible.irreflexive leftArrow rightArrow different
    (labels s left leftArrow) (labels t right rightArrow) scopes⟩

set_option maxHeartbeats 1500000 in
theorem actual_pc_conflict_has_original_counterpair
    (valid : BaseMAG mag) (equiv : MarkovEquivalent mag reference) (direct : graph.parent = mag.directed)
    (level : V → Name query.treatment)
    (labels : ∀ x, HasNode Normal x → ∀ edge : graph.parent query.treatment x, HasTreatmentRow query edge (level x))
    {s t : V} {middle : List V}
    (leftArrow : mag.directed query.treatment s) (rightArrow : mag.directed query.treatment t)
    (leftActive : Active s) (rightActive : Active t)
    (different : level s ≠ level t) (path : ActualPcPath mag Active s false t false middle) :
    ∃ bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have bySpouses (route : Walk (ActiveSpouses mag Active) s t) :
      ∃ bidirected, DiagramInClass reference graph bidirected ∧
        OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] :=
    conflict_from_active_spouse_path query valid equiv (symmetric_original_is_compatible valid) direct level labels
      (direct.symm ▸ leftArrow) (direct.symm ▸ rightArrow) leftActive rightActive different
      (lift_active_spouse_path (includes_symmetricDiagram mag) route)
  have byBow {p x : V} (invisible : InvisibleDirectedEdge mag p x)
      (route : Walk (ActiveSpouses (bowedDiagram mag p x) Active) s t) :
      ∃ bidirected, DiagramInClass reference graph bidirected ∧
        OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] :=
    conflict_from_active_spouse_path query valid equiv (invisible_arrow_has_compatible_bow valid invisible).1
      direct level labels (direct.symm ▸ leftArrow) (direct.symm ▸ rightArrow) leftActive rightActive different route
  cases path with
  | single edge =>
    rcases edge with pair | ⟨_, forward⟩ | ⟨_, backwards⟩
    · exact bySpouses (.tail (.refl _) ⟨leftActive, rightActive, pair⟩)
    · exact byBow forward (.tail (.refl _)
        ⟨leftActive, rightActive, .inl (invisible_arrow_has_compatible_bow valid forward).2.2⟩)
    · exact byBow backwards (.tail (.refl _)
        ⟨leftActive, rightActive, .inr (invisible_arrow_has_compatible_bow valid backwards).2.2⟩)
  | prepend entering firstActive rest =>
    obtain ⟨last, lastActive, middleSpouses, ending⟩ := internal_spouse_chain rest firstActive rfl rfl
    rcases entering with leftSpouse | ⟨_, firstArrow⟩ | ⟨impossible, _⟩
    · have firstStep : ActiveSpouses mag Active s _ := ⟨leftActive, firstActive, leftSpouse⟩
      have initial := (Walk.tail (.refl _) firstStep).trans middleSpouses
      rcases ending with rightSpouse | lastArrow
      · exact bySpouses (.tail initial ⟨lastActive, rightActive, rightSpouse⟩)
      · obtain ⟨_, old, extra⟩ := invisible_arrow_has_compatible_bow valid lastArrow
        exact byBow lastArrow (.tail (lift_active_spouse_path old initial) ⟨lastActive, rightActive, .inr extra⟩)
    · rcases ending with rightSpouse | lastArrow
      · obtain ⟨_, old, extra⟩ := invisible_arrow_has_compatible_bow valid firstArrow
        have firstStep : ActiveSpouses (bowedDiagram mag s _) Active s _ := ⟨leftActive, firstActive, .inl extra⟩
        have initial := (Walk.tail (.refl _) firstStep).trans
          (lift_active_spouse_path old middleSpouses)
        exact byBow firstArrow (.tail initial ⟨lastActive, rightActive,
          rightSpouse.imp (fun e => old.2 e) (fun e => old.2 e)⟩)
      · exact two_directed_endpoints_give_original_counterpair query valid equiv direct level labels
          (Ne.symm firstActive.1) leftArrow rightArrow firstArrow lastArrow
          leftActive firstActive lastActive rightActive middleSpouses different
    · cases impossible

#print axioms actual_pc_conflict_has_original_counterpair

end CtfLean.PAGParallelPcConflict
