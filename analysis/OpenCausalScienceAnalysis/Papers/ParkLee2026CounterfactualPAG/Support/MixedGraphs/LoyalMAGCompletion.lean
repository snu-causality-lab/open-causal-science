import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CircleComponentOrientation

/-! The completion underlying Zhang–Spirtes' loyal equivalent graph.
The graph construction is expressed directly in terms of invariant heads. -/

namespace CtfLean.LoyalMAGCompletion

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkSchedule LEGMarkEquivalence LEGInducedCover CircleComponentOrientation

variable {V : Type}

def InvariantHead (base : Diagram V) (x y : V) : Prop :=
  ∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate → HeadInto candidate x y

def CirclePair (base : Diagram V) (x y : V) : Prop :=
  ¬ InvariantHead base x y ∧ ¬ InvariantHead base y x

def circleSubdiagram (base : Diagram V) : Diagram V :=
  ⟨fun x y => base.directed x y ∧ CirclePair base x y,
    fun x y => base.bidirected x y ∧ CirclePair base x y⟩

def completeWith (base circles : Diagram V) : Diagram V :=
  ⟨fun x y => GraphAdj base x y ∧
      ((InvariantHead base x y ∧ ¬ InvariantHead base y x) ∨
        (CirclePair base x y ∧ circles.directed x y)),
    fun x y => GraphAdj base x y ∧ InvariantHead base x y ∧ InvariantHead base y x⟩

private theorem circle_acyclic {base : Diagram V} (mag : BaseMAG base) :
    Acyclic (circleSubdiagram base) := by
  intro x y edge returns
  exact mag.acyclic x y edge.1
    (ancestor_mono (r := (circleSubdiagram base).directed) (fun {_ _} e => e.1) returns)

private theorem circle_ancestral {base : Diagram V} (mag : BaseMAG base) {x y : V}
    (pair : Spouses (circleSubdiagram base) x y) :
    ¬ Ancestor (circleSubdiagram base).directed x y ∧ ¬ Ancestor (circleSubdiagram base).directed y x := by
  have old : Spouses base x y := pair.imp And.left And.left
  have ancestry := mag.ancestral x y old
  exact ⟨fun p => ancestry.1 (ancestor_mono (r := (circleSubdiagram base).directed)
      (fun {_ _} e => e.1) p), fun p => ancestry.2 (ancestor_mono
      (r := (circleSubdiagram base).directed) (fun {_ _} e => e.1) p)⟩

private theorem head_and_tail_impossible {g : Diagram V} (mag : BaseMAG g) {x y : V}
    (arrow : g.directed x y) (headAtX : HeadInto g y x) : False := by
  rcases headAtX with backwards | pairs
  · exact mag.acyclic x y arrow (.tail (.refl y) backwards)
  · exact (mag.ancestral y x pairs).2 (.tail (.refl x) arrow)

theorem complete_preserves_directed_edges {base circles : Diagram V} (mag : BaseMAG base)
    (retainsCircles : Subrel (circleSubdiagram base).directed circles.directed) :
    Subrel base.directed (completeWith base circles).directed := by
  classical
  intro x y arrow
  have noOppositeInvariant : ¬ InvariantHead base y x := by
    intro fixedHead
    exact head_and_tail_impossible mag arrow
      (fixedHead base mag (fun _ _ _ _ _ _ => Iff.rfl))
  by_cases fixed : InvariantHead base x y
  · exact ⟨.inl arrow, .inl ⟨fixed, noOppositeInvariant⟩⟩
  · have bothVary : CirclePair base x y := ⟨fixed, noOppositeInvariant⟩
    exact ⟨.inl arrow, .inr ⟨bothVary, retainsCircles ⟨arrow, bothVary⟩⟩⟩

theorem complete_spouses_are_invariant {base circles : Diagram V} {x y : V}
    (pair : Spouses (completeWith base circles) x y) (candidate : Diagram V)
    (maximalAncestral : BaseMAG candidate) (equivalent : MarkovEquivalent base candidate) :
    Spouses candidate x y := by
  have twoHeads : InvariantHead base x y ∧ InvariantHead base y x :=
    pair.elim And.right (fun opposite => ⟨opposite.2.2, opposite.2.1⟩)
  have atY := twoHeads.1 candidate maximalAncestral equivalent
  have atX := twoHeads.2 candidate maximalAncestral equivalent
  rcases atY with directed | spouses
  · exact (head_and_tail_impossible maximalAncestral directed atX).elim
  · exact spouses

/-- The orientation premise of Zhang–Spirtes, Fact 3, for this semantic
presentation of the PAG circle edges. -/
def ValidCircleCompletion (base : Diagram V) : Prop :=
  ∀ oriented : Diagram V, BaseMAG oriented →
    (∀ x y, ¬ oriented.bidirected x y) →
    (∀ x y, GraphAdj (circleSubdiagram base) x y ↔ GraphAdj oriented x y) →
    (∀ x y z, ¬ UnshieldedCollider oriented x y z) →
    BaseMAG (completeWith base oriented) ∧ MarkovEquivalent base (completeWith base oriented)

/-- Once the two PAG graphical premises are available, construct the
loyal equivalent graph: retain the circle subgraph's directed arrows in
a collider-free orientation, complete all edges, and prove the invariant
spouse and retained-arrow clauses. -/
theorem loyal_MAG_exists_of_circle_completion {base : Diagram V} (mag : BaseMAG base)
    (finite : Enumerated V)
    (circleColliderFree : ∀ x y z, ¬ UnshieldedCollider (circleSubdiagram base) x y z)
    (valid : ValidCircleCompletion base) :
    ∃ leg, LoyalEquivalent base leg := by
  obtain ⟨oriented, dag, pure, skeleton, retains, noCollider⟩ := collider_free_DAG_extension finite
    (circleSubdiagram base) (circle_acyclic mag) (fun _ _ => circle_ancestral mag) circleColliderFree
  obtain ⟨maximalAncestral, equivalent⟩ := valid oriented dag pure skeleton noCollider
  exact ⟨completeWith base oriented, maximalAncestral, equivalent,
    complete_preserves_directed_edges mag retains, fun _ _ => complete_spouses_are_invariant⟩

#print axioms complete_preserves_directed_edges
#print axioms complete_spouses_are_invariant
#print axioms loyal_MAG_exists_of_circle_completion

end CtfLean.LoyalMAGCompletion
