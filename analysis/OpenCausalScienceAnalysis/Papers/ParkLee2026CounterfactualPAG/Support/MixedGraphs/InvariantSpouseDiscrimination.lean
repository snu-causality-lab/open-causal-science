import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalHeadSaturatedAncestry

/-! A run of invariant spouses and invariant parents discriminates the
next incidence uniformly across all Markov-equivalent MAGs. -/

namespace CtfLean.InvariantSpouseDiscrimination

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders InvariantOrderedColliders
open LoyalHeadSaturatedPaths

variable {V : Type} {base : Diagram V}

/-- Each edge has two invariant arrowheads. Each interior vertex is an
invariant parent of the final vertex of the discriminating path. -/
inductive InvariantSpouseParentRun (base : Diagram V) (target : V) : V → List V → V → Prop
  | edge : Spouses (headSaturated base) x y → InvariantSpouseParentRun base target x [] y
  | prepend : Spouses (headSaturated base) x y → InvariantTail base y target →
      InvariantSpouseParentRun base target y rest z → InvariantSpouseParentRun base target x (y :: rest) z

private theorem spouse_marks {g : Diagram V} {x y : V} (pair : Spouses g x y) :
    markedEdge g x true y true := .inr (.inr ⟨rfl, rfl, pair⟩)

theorem InvariantSpouseParentRun.toMixedWalk {s t x : V} {inside : List V}
    (run : InvariantSpouseParentRun base t s inside x)
    (candidate : Diagram V) (mag : BaseMAG candidate) (same : MarkovEquivalent base candidate) :
    MixedWalk candidate (ParentCollider candidate t) s true x true inside := by
  induction run with
  | edge pair => exact .edge (spouse_marks (complete_spouses_are_invariant pair candidate mag same))
  | prepend pair parent _ ih =>
    exact .prepend (spouse_marks (complete_spouses_are_invariant pair candidate mag same))
      ⟨rfl, rfl, parent candidate mag same⟩ ih

private theorem InvariantSpouseParentRun.final_head {s t x p : V} {prior : List V}
    (run : InvariantSpouseParentRun base t s (prior ++ [p]) x) : InvariantHead base p x := by
  induction prior generalizing s with
  | nil =>
    cases run with
    | prepend _ _ tail =>
      cases tail with
      | edge pair => exact pair.elim (fun e => e.2.1) (fun e => e.2.2)
  | cons q rest ih =>
    cases run with
    | prepend _ _ tail => exact ih tail

private theorem tail_of_absent_head {g : Diagram V} {x y : V}
    (adj : GraphAdj g x y) (absent : ¬ HeadInto g y x) : g.directed x y := by
  rcases adj with direct | reverse | pair
  · exact direct
  · exact (absent (.inl reverse)).elim
  · exact (absent (.inr (pair.elim Or.inr Or.inl))).elim

/-- R4 for the invariant spouse parent run in the tail-augmentation
argument. The terminal incidence is constant across the whole class. -/
theorem invariant_spouse_parent_run_fixes_terminal_mark (baseMAG : BaseMAG base)
    {s p c t : V} {prior : List V}
    (run : InvariantSpouseParentRun base t s (prior ++ [p]) c)
    (simple : (s :: (prior ++ [p, c, t])).Nodup)
    (unshielded : ¬ GraphAdj base s t) (final : GraphAdj base c t) :
    InvariantHead base t c ∨ InvariantTail base c t := by
  classical
  have discriminates (candidate : Diagram V) (mag : BaseMAG candidate) (same : MarkovEquivalent base candidate) :
      Discriminates candidate s p c t prior :=
    ⟨simple, fun adj => unshielded ((equivalent_same_skeleton baseMAG mag same s t).mpr adj),
      ⟨true, true, run.toMixedWalk candidate mag same⟩,
      (equivalent_same_skeleton baseMAG mag same c t).mp final⟩
  have source := discriminates base baseMAG (fun _ _ _ _ _ _ => Iff.rfl)
  by_cases marked : HeadInto base t c
  · apply Or.inl
    intro candidate mag same
    have agreement := equivalent_MAGs_agree_on_discriminated baseMAG mag same s p c t prior
      source (discriminates candidate mag same)
    have asCollider : TripleCollider base p c t :=
      ⟨run.final_head base baseMAG (fun _ _ _ _ _ _ => Iff.rfl), marked⟩
    exact (agreement.mp asCollider).2
  · apply Or.inr
    intro candidate mag same
    have dest := discriminates candidate mag same
    apply tail_of_absent_head dest.final
    intro head
    have agreement := equivalent_MAGs_agree_on_discriminated baseMAG mag same s p c t prior source dest
    exact marked (agreement.mpr ⟨run.final_head candidate mag same, head⟩).2

#print axioms invariant_spouse_parent_run_fixes_terminal_mark

end CtfLean.InvariantSpouseDiscrimination
