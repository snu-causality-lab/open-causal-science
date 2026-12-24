import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalHeadSaturatedPaths

/-! In a shortest tail-augmented route, any tail that is still a circle
in the PAG must occur on the first edge. -/

namespace CtfLean.LoyalHeadSaturatedAncestry

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance
open LoyalHeadSaturatedPaths LoyalCompletionAncestry ShortestDirectedRoutes

variable {V : Type} {base circle : Diagram V}

private theorem fixed_head_of_saturated_arrow {x y : V}
    (arrow : (headSaturated base).directed x y) : InvariantHead base x y := by
  rcases arrow.2 with invariant | impossible
  · exact invariant.1
  · exact impossible.2.elim

private theorem invariant_tail_or_circle {x y : V}
    (arrow : (headSaturated base).directed x y) : InvariantTail base x y ∨ CircleAt base x y := by
  classical
  rcases arrow.2 with invariant | impossible
  · by_cases tail : InvariantTail base x y
    · exact .inl tail
    · exact .inr ⟨invariant.2, tail⟩
  · exact impossible.2.elim

private theorem saturated_arrows_are_completed :
    Subrel (headSaturated base).directed (completeWith base circle).directed := by
  intro _ _ edge
  rcases edge.2 with heads | impossible
  · exact ⟨edge.1, .inl heads⟩
  · exact impossible.2.elim

theorem head_saturated_is_acyclic_and_ancestral (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) (orientAcyclic : Acyclic circle)
    (pure : ∀ x y, ¬ circle.bidirected x y)
    (sameCircles : ∀ x y, GraphAdj (circleSubdiagram base) x y ↔ GraphAdj circle x y)
    (keeps : Subrel (circleSubdiagram base).directed circle.directed) :
    Acyclic (headSaturated base) ∧
      ∀ x y, Spouses (headSaturated base) x y →
        ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x := by
  have ⟨acyclic, ancestral⟩ := loyal_completion_is_acyclic_and_ancestral mag balance
    orientAcyclic pure sameCircles keeps
  constructor
  · intro x y e returns
    exact acyclic (saturated_arrows_are_completed e) (ancestor_mono saturated_arrows_are_completed returns)
  · intro x y paired
    have forbidden := ancestral x y paired
    exact ⟨fun r => forbidden.1 (ancestor_mono saturated_arrows_are_completed r),
      fun r => forbidden.2 (ancestor_mono saturated_arrows_are_completed r)⟩

private theorem circle_tail_after_head_shortens (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {x y z : V} (first : (headSaturated base).directed x y)
    (second : (headSaturated base).directed y z) (circleTail : CircleAt base y z) :
    (headSaturated base).directed x z := by
  have xy : x ≠ y := fun equal => acyclic first (equal ▸ .refl x)
  have yz : y ≠ z := fun equal => acyclic second (equal ▸ .refl y)
  have xz : x ≠ z := by
    intro equal
    subst z
    exact acyclic first (.tail (.refl y) second)
  have fixed := balance x y z xy yz xz (fixed_head_of_saturated_arrow first) circleTail second.1
  have head : HeadInto (headSaturated base) x z := completed_marks_keep_invariant_head mag fixed
  rcases head with arrow | paired
  · exact arrow
  · exact ((ancestral _ _ paired).1 (.tail (.tail (.refl x) first) second)).elim

theorem saturated_shortest_suffix_invariant (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {x y t : V} {within : V → Prop} {rest : List V}
    (shortest : ShortestTo (headSaturated base) within x (y :: rest) t)
    (first : (headSaturated base).directed x y)
    (tail : DirectedRoute (headSaturated base).directed y rest t) :
    DirectedRoute (InvariantTail base) y rest t := by
  induction tail generalizing x with
  | here y => exact .here y
  | @step y z after t second later ih =>
    have fixed : InvariantTail base y z := by
      rcases invariant_tail_or_circle second with invariant | variableTail
      · exact invariant
      · have shorter := shortest.minimum (z :: after) t
          (.step (circle_tail_after_head_shortens mag balance acyclic ancestral first second variableTail) later)
          shortest.target
        simp only [List.length_cons] at shorter
        omega
    refine .step fixed (ih ?_ second)
    refine ⟨.step second later, shortest.target, ?_⟩
    intro other last route allowed
    exact Nat.le_of_succ_le_succ (shortest.minimum (y :: other) last (.step first route) allowed)

theorem invariant_tail_route_is_shared {s t : V} {after : List V}
    (route : DirectedRoute (InvariantTail base) s after t)
    (candidate : Diagram V) (mag : BaseMAG candidate) (equivalent : MarkovEquivalent base candidate) :
    DirectedRoute candidate.directed s after t := by
  induction route with
  | here s => exact .here s
  | step fixed _ ih => exact .step (fixed candidate mag equivalent) ih

#print axioms head_saturated_is_acyclic_and_ancestral
#print axioms saturated_shortest_suffix_invariant
#print axioms invariant_tail_route_is_shared

end CtfLean.LoyalHeadSaturatedAncestry
