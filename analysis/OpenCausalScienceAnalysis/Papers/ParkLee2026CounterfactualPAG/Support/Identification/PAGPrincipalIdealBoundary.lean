import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrecedenceComponents
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryBoundaryInputs

/-! Every actual principal ideal satisfies the two conditions in
the manuscript's ordinary-kernel boundary extraction lemma. -/

namespace CtfLean.PAGPrincipalIdealBoundary

open BowDownward LatentProjection LoyalMAGCompletion PAGVisibleColliderTransfer
open PAGParallelAncestry PAGParallelPrefixPc PAGRootedCompletion
open PAGStandardAugmentation PAGParallelOrientedRows
open PAGOrdinaryKernelCombination PAGPrecedenceComponents PAGPrincipalIdealWeights

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}
variable {D C : V → Prop}

private theorem reverse_adj {p x : V} (adjacent : GraphAdj reference p x) : GraphAdj reference x p :=
  adjacent.elim (fun h => .inr (.inl h))
    (fun h => h.elim Or.inl (fun spouse => .inr (.inr (spouse.elim Or.inr Or.inl))))

theorem downset_has_no_crossing_invisible_arrowhead (down : Downset reference D C)
    {p x : V} (ambientP : D p) (outside : ¬ C p) (inside : C x)
    (edge : PcIncidence reference p false x true) : False :=
  outside (down.2 p x
    (show ReachWithin (PrecedenceArc reference) D p x from
      (ReachWithin.refl ambientP).tail
        ⟨⟨edge.1, edge.2.1, edge.2.2.1, nofun, nofun⟩, .inl (edge.2.2.2.2 rfl)⟩
        (down.1 x inside)) inside)

theorem downset_retains_buckets (down : Downset reference D C)
    (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    (ambientWhole : ∀ x y, D x → bucket x = bucket y → D y) :
    ∀ x y, C x → bucket x = bucket y → C y := by
  intro x y inside same
  have original := connected y x same.symm
  have conversion {v w : V} (source : bucket v = bucket y)
      (edge : possibleParent reference v w) (target : bucket w = bucket y) :
      PrecedenceArc reference v w := by
    have same := source.trans target.symm
    have circles := (membership v w edge.1).mp same
    exact ⟨⟨edge.1, internal_possible_parent_is_invisible membership v w same edge,
      internal_possible_parent_is_invisible membership w v same.symm ⟨reverse_adj edge.1, circles.1⟩,
      nofun, nofun⟩, .inr circles⟩
  have reach {start stop : V} (startThere : bucket start = bucket y)
      (route : IntrinsicSinks.Walk (fun p q => possibleParent reference p q ∧ bucket q = bucket y) start stop) :
      ReachWithin (PrecedenceArc reference) D start stop ∧ bucket stop = bucket y := by
    induction route with
    | refl =>
      exact ⟨.refl (ambientWhole x start (down.1 x inside) (same.trans startThere.symm)), startThere⟩
    | @tail prev last _ step ih =>
      exact ⟨ih.1.tail (conversion ih.2 step.1 step.2)
        (ambientWhole x last (down.1 x inside) (same.trans step.2.symm)), step.2⟩
  exact down.2 y x (reach original.1 original.2).1 inside

/-- The source and target sets here are taken in the identical original
PAG, with full-PAG visibility and the actual reachability quotient. -/
theorem principal_ideal_satisfies_boundary_extraction [Finite V] (p : Component reference D)
    (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    (ambientWhole : ∀ x y, D x → bucket x = bucket y → D y) :
    (∀ x y, vertices reference D (principal p) x → bucket x = bucket y →
      vertices reference D (principal p) y) ∧
    (∀ u v, D u → ¬ vertices reference D (principal p) u →
      vertices reference D (principal p) v → ¬ PcIncidence reference u false v true) := by
  have down : Downset reference D (vertices reference D (principal p)) := by
    refine ⟨fun _ inC => inC.1, ?_⟩
    rintro u v route ⟨inV, componentIn⟩
    exact ⟨route.1, mem_principal.mpr
      (((component_order_exact reference D ⟨u, route.1⟩ ⟨v,inV⟩).mpr route).trans
        (mem_principal.mp componentIn))⟩
  exact ⟨downset_retains_buckets down membership connected ambientWhole,
    fun _ _ ambient outside inside => downset_has_no_crossing_invisible_arrowhead down ambient outside inside⟩

#print axioms principal_ideal_satisfies_boundary_extraction

end CtfLean.PAGPrincipalIdealBoundary
