import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredReversalPair

/-! Reachability after a covered directed reversal. The only ancestry
which need not be present in the intermediate spouse graph starts
at the new tail and can instead start at the new head. -/

namespace CtfLean.CoveredReversalAncestry

open BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkSelection LEGMarkSchedule CoveredMarkLegitimacy CoveredReversalPair

variable {V : Type} {g : Diagram V} {a b : V}

theorem endpoints_distinct (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b) : a ≠ b := by
  intro equal
  subst b
  exact mag.acyclic a a cover.arrow (.refl a)

theorem cover_blocks_alternate_path (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b) :
    ¬ Ancestor (DeleteArrow g a b) a b := by
  intro path
  cases path with
  | refl => exact mag.acyclic a a cover.arrow (.refl a)
  | @tail p _ prior final =>
    have notTail : p ≠ a := fun equal => final.2 ⟨equal, rfl⟩
    have intoTail := ((cover.parents p).mp final.1).resolve_right notTail
    exact mag.acyclic p a intoTail (ancestor_mono (fun {_ _} edge => edge.1) prior)

theorem covered_reverse_ancestor (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b)
    {x y : V} (path : Ancestor (reverseCoveredArrow g a b).directed x y) :
    Ancestor (DeleteArrow g a b) x y ∨ (x = b ∧ Ancestor (DeleteArrow g a b) a y) := by
  induction path with
  | refl => exact .inl (.refl _)
  | @tail p q prior step ih =>
    rcases step with kept | newEdge
    · exact ih.elim (fun stays => .inl (.tail stays kept))
        (fun fresh => .inr ⟨fresh.1, .tail fresh.2 kept⟩)
    · obtain ⟨rfl, rfl⟩ := newEdge
      rcases ih with stays | fresh
      · cases stays with
        | refl => exact .inr ⟨rfl, .refl _⟩
        | @tail predecessor _ priorPath incoming =>
          have intoA := ((cover.parents predecessor).mp incoming.1).resolve_right
            (fun equal => incoming.2 ⟨equal, rfl⟩)
          exact .inl (.tail priorPath ⟨intoA, fun cut => endpoints_distinct mag cover cut.2⟩)
      · exact (cover_blocks_alternate_path mag cover fresh.2).elim

theorem covered_reverse_acyclic (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b) :
    Acyclic (reverseCoveredArrow g a b) := by
  intro x y edge returns
  rcases edge with old | ⟨rfl, rfl⟩
  · rcases covered_reverse_ancestor mag cover returns with oldReturn | ⟨rfl, shifted⟩
    · exact mag.acyclic x y old.1 (ancestor_mono (fun {_ _} e => e.1) oldReturn)
    · have notTail : x ≠ a := fun equal => old.2 ⟨equal, rfl⟩
      have intoA := ((cover.parents x).mp old.1).resolve_right notTail
      exact mag.acyclic x a intoA (ancestor_mono (fun {_ _} e => e.1) shifted)
  · exact (covered_reverse_ancestor mag cover returns).elim (cover_blocks_alternate_path mag cover)
      (fun shifted => endpoints_distinct mag cover shifted.1)

theorem covered_reverse_ancestral (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b)
    (x y : V) (pair : Spouses (reverseCoveredArrow g a b) x y) :
    ¬ Ancestor (reverseCoveredArrow g a b).directed x y ∧
      ¬ Ancestor (reverseCoveredArrow g a b).directed y x := by
  have excludes {s t : V} (spouse : Spouses g s t)
      (path : Ancestor (reverseCoveredArrow g a b).directed s t) : False := by
    rcases covered_reverse_ancestor mag cover path with old | ⟨rfl, shifted⟩
    · exact (mag.ancestral s t spouse).1 (ancestor_mono (fun {_ _} e => e.1) old)
    · exact (mag.ancestral a t ((cover.spouses t).mpr spouse)).1
        (ancestor_mono (fun {_ _} e => e.1) shifted)
  exact ⟨excludes pair, excludes (pair.elim Or.inr Or.inl)⟩

theorem covered_reverse_intermediate_skeleton (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b)
    (x y : V) : GraphAdj (reverseCoveredArrow g a b) x y ↔ GraphAdj (markChanged g a b) x y := by
  have rev : (reverseCoveredArrow g a b).directed b a := .inr ⟨rfl, rfl⟩
  exact ((reverse_mark_change rev).sameSkeleton x y).symm.trans
    ((reversed_mark_change_same_intermediate mag cover).skeleton x y)

#print axioms covered_reverse_ancestor
#print axioms covered_reverse_acyclic
#print axioms covered_reverse_ancestral
#print axioms covered_reverse_intermediate_skeleton

end CtfLean.CoveredReversalAncestry
