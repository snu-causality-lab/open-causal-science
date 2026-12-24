import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGSeedFromPAG

/-! Orienting the PAG's circle skeleton from later to earlier in a
perfect elimination order gives the specific seed used by reverse search. -/

namespace CtfLean.LEGPerfectEliminationSeed

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open LEGMarkEquivalence LoyalMAGCompletion PAGLoyalReversalWalk
open CircleComponentOrientation LEGSeedFromPAG

variable {V : Type} {base : Diagram V}

def PerfectElimination (g : Diagram V) (rank : V → Nat) : Prop :=
  ∀ {x y z}, x ≠ z → GraphAdj g x y → GraphAdj g z y →
    rank y < rank x → rank y < rank z → GraphAdj g x z

def orientLaterToEarlier (g : Diagram V) (rank : V → Nat) : Diagram V :=
  ⟨fun x y => GraphAdj g x y ∧ rank y < rank x, fun _ _ => False⟩

private theorem adjacent_symm {g : Diagram V} {x y : V} (edge : GraphAdj g x y) :
    GraphAdj g y x :=
  edge.elim (fun arrow => .inr (.inl arrow)) fun remaining =>
    remaining.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem rank_nonincreasing {g : Diagram V} {rank : V → Nat} {x y : V}
    (path : Ancestor (orientLaterToEarlier g rank).directed x y) : rank y ≤ rank x := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ forward ih => exact Nat.le_trans (Nat.le_of_lt forward.2) ih

theorem orientation_specs (g : Diagram V) (rank : V → Nat) (distinctRank : Function.Injective rank)
    (loopless : ∀ x, ¬ GraphAdj g x x) (perfect : PerfectElimination g rank) :
    let orient := orientLaterToEarlier g rank
    BaseMAG orient ∧ (∀ x y, ¬ orient.bidirected x y) ∧
      (∀ x y, GraphAdj g x y ↔ GraphAdj orient x y) ∧
      (∀ x y z, ¬ UnshieldedCollider orient x y z) := by
  let orient := orientLaterToEarlier g rank
  have pure (x y : V) : ¬ orient.bidirected x y := id
  have acyclic : Acyclic orient := by
    intro x y a back
    exact (Nat.not_lt_of_ge (rank_nonincreasing back)) a.2
  have skeleton (x y : V) : GraphAdj g x y ↔ GraphAdj orient x y := by
    constructor
    · intro edge
      rcases Nat.lt_trichotomy (rank x) (rank y) with early | same | late
      · exact .inr (.inl ⟨adjacent_symm edge, early⟩)
      · exact (loopless x ((distinctRank same).symm ▸ edge)).elim
      · exact .inl ⟨edge, late⟩
    · rintro (forward | backward | pair)
      · exact forward.1
      · exact adjacent_symm backward.1
      · exact (pair.elim (pure x y) (pure y x)).elim
  refine ⟨pure_acyclic_is_MAG pure acyclic, pure, skeleton, ?_⟩
  intro x y z collider
  have incoming {u v : V} (head : HeadInto orient u v) : orient.directed u v :=
    head.elim id (fun pair => (pair.elim (pure u v) (pure v u)).elim)
  have left := incoming collider.2.2.1
  have right := incoming collider.2.2.2
  exact collider.2.1 ((skeleton x z).mp (perfect collider.1 left.1 right.1 left.2 right.2))

def seedOfRank (base : Diagram V) (rank : V → Nat) : Diagram V :=
  completeWith base (orientLaterToEarlier (circleSubdiagram base) rank)

theorem seed_of_perfect_elimination (mag : BaseMAG base) (finite : Enumerated V) (rank : V → Nat)
    (distinctRank : Function.Injective rank) (perfect : PerfectElimination (circleSubdiagram base) rank) :
    LoyalRepresentative base (seedOfRank base rank) := by
  have circleLoopless (x : V) : ¬ GraphAdj (circleSubdiagram base) x x := by
    rintro (outward | inward | pair)
    · exact mag.acyclic x x outward.1 (.refl _)
    · exact mag.acyclic x x inward.1 (.refl _)
    · exact (mag.ancestral x x (pair.imp And.left And.left)).1 (.refl _)
  obtain ⟨circleMAG, pure, skeleton, unshielded⟩ :=
    orientation_specs (circleSubdiagram base) rank distinctRank circleLoopless perfect
  exact completed_PAG_seed_is_leg mag finite _ circleMAG pure skeleton unshielded

#print axioms orientation_specs
#print axioms seed_of_perfect_elimination

end CtfLean.LEGPerfectEliminationSeed
