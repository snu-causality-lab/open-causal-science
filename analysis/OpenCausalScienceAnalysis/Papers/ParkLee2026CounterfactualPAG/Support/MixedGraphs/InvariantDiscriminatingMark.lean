import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1OrientationSupport

/-! R4 soundness for a path that discriminates the same center throughout
a Markov equivalence class. -/

namespace CtfLean.InvariantDiscriminatingMark

open BowDownward LatentProjection MSeparation MActiveWalks MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer
open LoyalMAGCompletion InvariantMarkBalance InvariantOrderedColliders OrderedMAGTriples

variable {V : Type} {base : Diagram V}

private theorem final_step_has_head_at_parent {g : Diagram V} {s p c t : V}
    {first last : Bool} {prior : List V}
    (route : MixedWalk g (ParentCollider g t) s first c last (prior ++ [p])) :
    markedEdge g p true c last := by
  induction prior generalizing s first with
  | nil =>
    cases route with
    | prepend _ parent tail =>
      cases tail with
      | edge edge =>
        obtain ⟨_, rfl, _⟩ := parent
        exact edge
  | cons _ _ ih =>
    cases route with
    | prepend _ _ tail => exact ih tail

private theorem tail_or_both_heads_before_center {g : Diagram V} {s p c t : V} {prior : List V}
    (path : Discriminates g s p c t prior) :
    g.directed c p ∨ HeadInto g p c := by
  obtain ⟨_, _, route⟩ := path.route
  have status := final_step_has_head_at_parent route
  rcases status with ⟨impossible, _, _⟩ | ⟨_, _, reverse⟩ | ⟨_, _, pair⟩
  · cases impossible
  · exact .inl reverse
  · exact .inr (.inr pair)

private theorem noncollider_on_discriminating_path_is_parent {g : Diagram V} (mag : BaseMAG g)
    {s p c t : V} {prior : List V} (path : Discriminates g s p c t prior)
    (noncollider : ¬ TripleCollider g p c t) : g.directed c t := by
  have pParent := ReciprocalDiscriminatingPaths.discriminating_interior_parent path
    (List.mem_append_right _ List.mem_cons_self)
  rcases path.final with forward | reverse | paired
  · exact forward
  · have backwards : HeadInto g t c := .inl reverse
    rcases tail_or_both_heads_before_center path with parent | head
    · exact (mag.acyclic _ _ reverse (.tail (.tail (.refl c) parent) pParent)).elim
    · exact (noncollider ⟨head, backwards⟩).elim
  · have towardC : HeadInto g t c := .inr (paired.elim Or.inr Or.inl)
    rcases tail_or_both_heads_before_center path with parent | head
    · exact ((mag.ancestral _ _ paired).1 (.tail (.tail (.refl c) parent) pParent)).elim
    · exact (noncollider ⟨head, towardC⟩).elim

/-- Every class-wide discriminating path fixes the last edge's mark at
the discriminated center. In the noncollider case, that vertex is a
parent of the endpoint in every representative. -/
theorem invariant_discrimination_fixes_terminal_mark (baseMAG : BaseMAG base)
    {s p c t : V} {prior : List V}
    (common : ∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate →
      Discriminates candidate s p c t prior) : InvariantHead base t c ∨ InvariantTail base c t := by
  classical
  have sourcePath := common base baseMAG (fun _ _ _ _ _ _ => Iff.rfl)
  by_cases collider : TripleCollider base p c t
  · apply Or.inl
    intro candidate candidateMAG equal
    have agreement := equivalent_MAGs_agree_on_discriminated baseMAG candidateMAG equal s p c t prior
      sourcePath (common candidate candidateMAG equal)
    exact (agreement.mp collider).2
  · apply Or.inr
    intro candidate candidateMAG equal
    have targetPath := common candidate candidateMAG equal
    have agreement := equivalent_MAGs_agree_on_discriminated baseMAG candidateMAG equal s p c t prior
      sourcePath targetPath
    exact noncollider_on_discriminating_path_is_parent candidateMAG targetPath (fun h => collider (agreement.mpr h))

#print axioms invariant_discrimination_fixes_terminal_mark

end CtfLean.InvariantDiscriminatingMark
