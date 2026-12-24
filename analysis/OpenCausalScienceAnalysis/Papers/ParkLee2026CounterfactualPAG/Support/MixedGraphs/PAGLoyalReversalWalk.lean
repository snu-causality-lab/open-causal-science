import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGReversalSchedule
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGCoverWalk

/-! Every step of the reversal schedule remains loyal to the same base
MAG. Using symmetric bidirected storage gives the exact endpoints for
the observation-agreement walk. -/

namespace CtfLean.PAGLoyalReversalWalk

open BowDownward LatentProjection MSeparation FiniteExogenous
open LEGMarkSelection LEGMarkSchedule CoveredMarkLegitimacy CoveredReversalPair CoveredReversalMaximality
open InvariantMarkBalance LEGReversalSpouses LEGReversalSchedule PAGCoverWalk

variable {V : Type} {base g h : Diagram V}

private theorem reversed_is_loyal {a b : V} (first : LoyalEquivalent base g)
    (finish : LoyalEquivalent base h) (cover : CoveredDirectedEdge g a b)
    (aligned : h.directed b a) :
    LoyalEquivalent base (reverseCoveredArrow g a b) := by
  obtain ⟨mag, inClass⟩ := covered_reversal_legitimate first.mag cover
  refine ⟨mag, MarkovEquivalent.trans first.equivalent inClass, ?_, first.invariant⟩
  intro x y fixed
  refine .inl ⟨first.loyal fixed, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact finish.mag.acyclic _ _ (finish.loyal fixed) (.tail (.refl _) aligned)

theorem loyal_symmetric_walk_of_sequence (path : CoveredReversalSequence g h)
    (first : LoyalEquivalent base g) (finish : LoyalEquivalent base h)
    (symmetric : (∀ ⦃x y⦄, g.bidirected x y → g.bidirected y x)) :
    ScreenedWalk (fun graph => LoyalEquivalent base graph ∧ (∀ ⦃x y⦄, graph.bidirected x y → graph.bidirected y x)) g h := by
  induction path with
  | same graph => exact .refl graph ⟨first, symmetric⟩
  | @step current target a b _ cover aligned _ ih =>
    have next := reversed_is_loyal first finish cover aligned
    exact .trans (.reversal ⟨first, symmetric⟩ ⟨next, symmetric⟩ cover) (ih next finish symmetric)

/-- A connected family of representatives for the observational cover.
Every intermediate is loyal to `base` in the full directed-edge sense. -/
theorem symmetric_loyal_screened_connected (finite : Enumerated V) (baseMAG : BaseMAG base)
    (balance : InvariantHeadBalance base)
    (first : LoyalEquivalent base g ∧ (∀ ⦃x y⦄, g.bidirected x y → g.bidirected y x))
    (last : LoyalEquivalent base h ∧ (∀ ⦃x y⦄, h.bidirected x y → h.bidirected y x)) :
    ScreenedWalk (fun graph => LoyalEquivalent base graph ∧ (∀ ⦃x y⦄, graph.bidirected x y → graph.bidirected y x)) g h := by
  have balanceHere := invariant_head_balance_at_equivalent baseMAG first.1.mag first.1.equivalent balance
  exact loyal_symmetric_walk_of_sequence
    (exact_sequence_between_symmetric_loyal_equivalents finite first.1 last.1 balanceHere first.2 last.2)
    first.1 last.1 first.2

/-- A representative of the MEC with only invariant bidirected edges.
Symmetric storage fixes the representation of the spouse relation. -/
abbrev LoyalRepresentative (base graph : Diagram V) : Prop :=
  BaseMAG graph ∧ MarkovEquivalent base graph ∧
    (∀ x y, Spouses graph x y → ∀ other, BaseMAG other →
      MarkovEquivalent base other → Spouses other x y) ∧
    (∀ ⦃x y⦄, graph.bidirected x y → graph.bidirected y x)

private theorem representative_invariant_spouses (current : LoyalRepresentative base g) :
    InvariantSpouses g :=
  fun x y pair other mag same =>
    current.2.2.1 x y pair other mag (MarkovEquivalent.trans current.2.1 same)

theorem representative_walk_of_sequence (path : CoveredReversalSequence g h)
    (first : LoyalRepresentative base g) : ScreenedWalk (LoyalRepresentative base) g h := by
  induction path with
  | same graph => exact .refl graph first
  | step sourceMAG cover _ _ ih =>
    have ⟨nextMAG, same⟩ := covered_reversal_legitimate sourceMAG cover
    have next : LoyalRepresentative base (reverseCoveredArrow _ _ _) :=
      ⟨nextMAG, MarkovEquivalent.trans first.2.1 same, first.2.2.1, first.2.2.2⟩
    exact .trans (.reversal first next cover) (ih next)

/-- Any two symmetric-storage LEGs of the equivalence class are
connected in the actual cover walk, including LEGs which disagree with
some directed edges of the reference graph. -/
theorem loyal_representatives_screened_connected (finite : Enumerated V) (baseMAG : BaseMAG base)
    (balance : InvariantHeadBalance base) (g h : Diagram V)
    (first : LoyalRepresentative base g) (last : LoyalRepresentative base h) :
    ScreenedWalk (LoyalRepresentative base) g h := by
  have balanceHere := invariant_head_balance_at_equivalent baseMAG first.1 first.2.1 balance
  have classEquality := MarkovEquivalent.trans (MarkovEquivalent.symm first.2.1) last.2.1
  exact representative_walk_of_sequence
    (exact_sequence_between_symmetric_invariant_spouse_mags finite first.1 last.1 classEquality balanceHere
      (representative_invariant_spouses first) (representative_invariant_spouses last) first.2.2.2 last.2.2.2)
    first

#print axioms loyal_symmetric_walk_of_sequence
#print axioms symmetric_loyal_screened_connected
#print axioms loyal_representatives_screened_connected

end CtfLean.PAGLoyalReversalWalk
