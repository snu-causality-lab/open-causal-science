import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantSpouseDiscrimination

/-! The propagation step along the invariant-spouse chain of a
head-saturated inducing path. -/

namespace CtfLean.HeadSaturatedSpouseStep

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance
open InvariantUnshieldedColliders LoyalHeadSaturatedPaths InvariantSpouseDiscrimination

variable {V : Type} {base : Diagram V}

private theorem head_then_arrow_at_adjacency {g : Diagram V} (mag : BaseMAG g) {x y z : V}
    (first : HeadInto g x y) (last : g.directed y z) (chord : GraphAdj g x z) : HeadInto g x z := by
  rcases chord with direct | reverse | pair
  · exact .inl direct
  · have reaches : Ancestor g.directed y x := .tail (.tail (.refl y) last) reverse
    rcases first with edge | spouse
    · exact (mag.acyclic x y edge reaches).elim
    · exact ((mag.ancestral x y spouse).2 reaches).elim
  · exact .inr pair

private theorem saturated_pair_heads {x y : V} (pair : Spouses (headSaturated base) x y) :
    InvariantHead base x y ∧ InvariantHead base y x :=
  pair.elim And.right (fun p => ⟨p.2.2, p.2.1⟩)

/-- If the next spouse is adjacent to the arrow's target, that adjacency
has an invariant head at the target. This is P1 for a variable tail and
ancestral mark propagation for an invariant tail. -/
theorem invariant_spouse_chain_propagates_target_head (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) {x y z : V}
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (pairs : Spouses (headSaturated base) x y)
    (arrow : (headSaturated base).directed y z) (adj : GraphAdj base x z) : InvariantHead base x z := by
  classical
  have head := (saturated_pair_heads pairs).1
  by_cases fixedTail : InvariantTail base y z
  · intro candidate candidateMAG equal
    have chord := (equivalent_same_skeleton mag candidateMAG equal x z).mp adj
    exact head_then_arrow_at_adjacency candidateMAG (head candidate candidateMAG equal)
      (fixedTail candidate candidateMAG equal) chord
  · rcases arrow.2 with invariant | impossible
    · exact balance x y z xy yz xz head ⟨invariant.2, fixedTail⟩ arrow.1
    · exact impossible.2.elim

theorem invariant_spouse_chain_step (mag : BaseMAG base) (balance : InvariantHeadBalance base) {x y z : V}
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (pairs : Spouses (headSaturated base) x y)
    (arrow : (headSaturated base).directed y z) (adj : GraphAdj base x z) :
    (headSaturated base).directed x z ∨ Spouses (headSaturated base) x z :=
  completed_marks_keep_invariant_head mag
    (invariant_spouse_chain_propagates_target_head mag balance xy yz xz pairs arrow adj)

/-- Encountering a nonneighbor at the start of the parent run forbids
ending that run with a variable tail at the discriminated vertex. -/
theorem invariant_spouse_parent_run_blocks_circle_tail (mag : BaseMAG base)
    {s p c t : V} {prior : List V} (run : InvariantSpouseParentRun base t s (prior ++ [p]) c)
    (simple : (s :: (prior ++ [p, c, t])).Nodup) (unshielded : ¬ GraphAdj base s t)
    (arrow : (headSaturated base).directed c t) (variableTail : ¬ InvariantTail base c t) : False := by
  rcases invariant_spouse_parent_run_fixes_terminal_mark mag run simple unshielded arrow.1 with fixedHead | fixedTail
  · rcases arrow.2 with invariant | impossible
    · exact invariant.2 fixedHead
    · exact impossible.2.elim
  · exact variableTail fixedTail

#print axioms invariant_spouse_chain_step
#print axioms invariant_spouse_parent_run_blocks_circle_tail

end CtfLean.HeadSaturatedSpouseStep
