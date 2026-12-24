import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGInducingVisibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcActualPath
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.AridInducingPaths
import Mathlib.Data.Nat.Find

/-! Jaber et al. (2018), Lemma 6 for an arbitrary induced set: the
vertices of a source district connect in its full induced MAG by a
collider path of invisible edges. Finding that path takes subsequences
of one source path, so it stays within the supplied set. -/

namespace CtfLean.PAGDistrictToMAGPc

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension
open InducedMAG ContainedMAGColliderSegments PAGInducingVisibility
open AridInducingPaths LEGResponseRepresentation InvisibleMAGBow
open PAGParallelSelectedPcSource PAGParallelPcActualPath

variable {V : Type} {source mag : Diagram V}

private abbrev BothHeads (source : Diagram V) (x y : V) : Prop :=
  InducingSegment source (fun _ => True) x true y true

private inductive SegmentChain (source : Diagram V) (inside : V → Prop) :
    V → V → List V → Prop
  | single {x y : V} : x ≠ y → BothHeads source x y → SegmentChain source inside x y []
  | prepend {x atNext y : V} {middle : List V} :
      x ≠ atNext → x ≠ y → x ∉ middle → BothHeads source x atNext →
      inside atNext → SegmentChain source inside atNext y middle →
      SegmentChain source inside x y (atNext :: middle)

private inductive ProjectedPath (source mag : Diagram V) (inside : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | single : BothHeads source s t → markedEdge mag s a t b →
      ProjectedPath source mag inside s a t b []
  | prepend : BothHeads source s x → markedEdge mag s a x true → inside x →
      ProjectedPath source mag inside x true t b middle → ProjectedPath source mag inside s a t b (x :: middle)

private theorem spouse_walk_is_collider_walk {inside : V → Prop} {s t : V}
    (walk : Ancestor (WithinSpouse source inside) s t) (distinct : s ≠ t) :
    ∃ middle, ColliderWalk source inside s true t true middle := by
  classical
  induction walk with
  | refl => exact (distinct rfl).elim
  | @tail p t _ edge ih =>
    have mark : markedEdge source p true t true := .inr (.inr ⟨rfl, rfl, edge.2.2⟩)
    by_cases revisits : s = p
    · exact ⟨[], .single (revisits.symm ▸ mark)⟩
    · obtain ⟨middle, prior⟩ := ih revisits
      exact ⟨middle ++ [p], prior.join rfl edge.1 (.single mark)⟩

private theorem all_head_path_has_segments {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : ColliderPath source inside s a t b middle) (left : a = true) (right : b = true) :
    SegmentChain source inside s t middle := by
  induction path with
  | single apart edge =>
    rw [left, right] at edge
    exact .single apart (singleton_segment edge)
  | prepend apart endApart unvisited edge present _ ih =>
    exact .prepend apart endApart unvisited (singleton_segment (left ▸ edge)) present (ih rfl right)

private theorem shortcut_at_projected_tail (projects : ProjectsTo source mag)
    {p x q : V} {a b c d : Bool}
    (first : BothHeads source p x) (last : BothHeads source x q)
    (left : markedEdge mag p a x b) (right : markedEdge mag x c q d)
    (missing : b = false ∨ c = false) :
    BothHeads source p q := by
  apply combine_source_inducing_segments first last trivial
  rcases missing with marker | marker
  · exact .inl ((projects.directed x p).mpr (directed_of_tail_right (marker ▸ left))).2
  · exact .inr ((projects.directed x q).mpr (directed_of_tail_left (marker ▸ right))).2

private theorem shortest_chain_projects_to_colliders (acyclic : Acyclic source)
    (projects : ProjectsTo source mag) {inside : V → Prop} {s t : V} {middle : List V}
    (chain : SegmentChain source inside s t middle)
    (minimal : ∀ shorter, shorter.Sublist middle → shorter.length < middle.length →
      ¬ SegmentChain source inside s t shorter) :
    ∃ a b, ProjectedPath source mag inside s a t b middle := by
  induction chain with
  | single apart pair =>
    obtain ⟨a, b, mark, _⟩ := projection_of_source_segment acyclic projects apart pair
    exact ⟨a, b, .single pair mark⟩
  | @prepend s x t middle firstApart lastApart absent pair held suffix ih =>
    have minimalTail (shorter : List V) (subset : shorter.Sublist middle) (less : shorter.length < middle.length) :
        ¬ SegmentChain source inside x t shorter := by
      intro can
      exact minimal (x :: shorter) (.cons_cons x subset) (Nat.succ_lt_succ less)
        (.prepend firstApart lastApart (fun seen => absent (subset.subset seen)) pair held can)
    obtain ⟨a, atX, incoming, _⟩ := projection_of_source_segment acyclic projects firstApart pair
    obtain ⟨fromX, b, after⟩ := ih minimalTail
    by_cases agrees : atX = true ∧ fromX = true
    · exact ⟨a, b, .prepend pair (agrees.1 ▸ incoming) held (agrees.2 ▸ after)⟩
    · have broken : atX = false ∨ fromX = false := by
        cases atX <;> cases fromX <;> simp_all
      exfalso
      cases suffix with
      | single different next =>
        cases after with
        | single _ outgoing =>
          exact minimal [] (.cons x .slnil) (by simp)
            (.single lastApart (shortcut_at_projected_tail projects pair next incoming outgoing broken))
      | @prepend _ y _ rest _ _ _ next admitted remaining =>
        cases after with
        | prepend _ outgoing _ _ =>
          have different : s ≠ y := fun equal => absent (equal ▸ List.mem_cons_self)
          have fresh : s ∉ rest := fun occurrence => absent (List.mem_cons_of_mem _ occurrence)
          exact minimal (y :: rest) (.cons x (List.Sublist.refl _)) (by simp)
            (.prepend different lastApart fresh
              (shortcut_at_projected_tail projects pair next incoming outgoing broken) admitted remaining)

private theorem projected_path_is_invisible (valid : BaseMAG mag)
    (acyclic : Acyclic source) (projects : ProjectsTo source mag)
    {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (route : ProjectedPath source mag inside s a t b middle) :
    ActualPcPath mag inside s a t b middle := by
  have convert {x y : V} {a b : Bool} (pair : BothHeads source x y) (mark : markedEdge mag x a y b) :
      ActualPcIncidence mag x a y b := by
    rcases mark with ⟨rfl, rfl, direct⟩ | ⟨rfl, rfl, back⟩ | ⟨_, _, spouse⟩
    · exact .inr (.inl ⟨rfl, projected_arrow_is_invisible_of_inducing_head valid acyclic projects direct pair⟩)
    · exact .inr (.inr ⟨rfl, projected_arrow_is_invisible_of_inducing_head valid acyclic projects back
        (inducingSegment_reverse pair)⟩)
    · exact .inl spouse
  induction route with
  | single pair mark => exact .single (convert pair mark)
  | prepend pair mark held _ ih => exact .prepend (convert pair mark) held ih

/-- The directed arrows on the resulting MAG path have inducing witnesses
into their source in the actual diagram, hence even original visibility
cannot invalidate the MAG half of the transfer. -/
theorem actual_district_has_Mag_invisible_collider_path
    (valid : BaseMAG mag) (compatible : CompatibleWith mag source)
    {inside : V → Prop} {s t : V}
    (connected : Ancestor (WithinSpouse source inside) s t) (distinct : s ≠ t) :
    ∃ a b interior, ActualPcPath mag inside s a t b interior := by
  classical
  obtain ⟨_, spouseWalk⟩ := spouse_walk_is_collider_walk connected distinct
  obtain ⟨_, _, initial, simple, keepsLeft, keepsRight⟩ := simplify_collider_walk spouseWalk distinct
  have initialChain := all_head_path_has_segments simple (keepsLeft rfl) (keepsRight rfl)
  let usable (n : Nat) : Prop := ∃ retained : List V, retained.length = n ∧ retained.Sublist initial ∧
    SegmentChain source inside s t retained
  have someChain : ∃ n, usable n := ⟨initial.length, initial, rfl, List.Sublist.refl _, initialChain⟩
  obtain ⟨short, size, subsequence, chain⟩ := Nat.find_spec someChain
  have noShorter (shorter : List V) (sub : shorter.Sublist short) (less : shorter.length < short.length) :
      ¬ SegmentChain source inside s t shorter := by
    intro can
    have bound := Nat.find_min' someChain (show usable shorter.length from
      ⟨shorter, rfl, sub.trans subsequence, can⟩)
    exact (Nat.not_le_of_gt (size ▸ less)) bound
  obtain ⟨a, b, projected⟩ := shortest_chain_projects_to_colliders compatible.acyclic compatible.projects chain noShorter
  exact ⟨a, b, short, projected_path_is_invisible valid compatible.acyclic compatible.projects projected⟩

#print axioms actual_district_has_Mag_invisible_collider_path

end CtfLean.PAGDistrictToMAGPc
