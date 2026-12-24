import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalMarkEquivalence

/-! Invariant-mark completion cannot create a directed or almost directed
triangle when Zhang's invariant-head balance property holds. -/

namespace CtfLean.LoyalCompletionTriangles

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance

variable {V : Type} {base circle : Diagram V}

private theorem class_reflexive (g : Diagram V) : MarkovEquivalent g g :=
  fun _ _ _ _ _ _ => Iff.rfl

private theorem edge_endpoints_different (mag : BaseMAG base) {x y : V}
    (edge : GraphAdj base x y) : x ≠ y := by
  intro same
  subst y
  rcases edge with forward | backward | spouse
  · exact mag.acyclic _ _ forward (.refl _)
  · exact mag.acyclic _ _ backward (.refl _)
  · exact (mag.ancestral _ _ spouse).1 (.refl _)

theorem completed_tail_is_not_invariant_head {x y : V}
    (arc : (completeWith base circle).directed x y) : ¬ InvariantHead base y x :=
  arc.2.elim And.right (fun result => result.1.2)

theorem completed_arrow_attainable_in_class (mag : BaseMAG base) {x y : V}
    (arc : (completeWith base circle).directed x y) :
    ∃ member : Diagram V, BaseMAG member ∧ MarkovEquivalent base member ∧ member.directed x y := by
  classical
  by_cases invariant : InvariantTail base x y
  · have same := class_reflexive base
    exact ⟨base, mag, same, invariant base mag same⟩
  · exact circle_can_be_tail mag arc.1 ⟨completed_tail_is_not_invariant_head arc, invariant⟩

private theorem fixed_head_forces_next_tail_in_triangle (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) {x y z : V}
    (stage₁ : (completeWith base circle).directed x y)
    (stage₂ : (completeWith base circle).directed y z)
    (stage₃ : (completeWith base circle).directed z x)
    (fixed : InvariantHead base x y) : InvariantTail base y z := by
  apply Classical.byContradiction
  intro notTail
  have xy := edge_endpoints_different mag stage₁.1
  have yz := edge_endpoints_different mag stage₂.1
  have zx := edge_endpoints_different mag stage₃.1
  have inCircle : CircleAt base y z := ⟨completed_tail_is_not_invariant_head stage₂, notTail⟩
  have missingHead := completed_tail_is_not_invariant_head stage₃
  exact missingHead (balance x y z xy yz zx.symm fixed inCircle stage₂.1)

private theorem no_directed_triangle_from_fixed_head (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) {x y z : V}
    (stage₁ : (completeWith base circle).directed x y)
    (stage₂ : (completeWith base circle).directed y z)
    (stage₃ : (completeWith base circle).directed z x)
    (fixed : InvariantHead base x y) : False := by
  have second := fixed_head_forces_next_tail_in_triangle mag balance stage₁ stage₂ stage₃ fixed
  have head₂ : InvariantHead base y z := fun model modelMAG same => .inl (second model modelMAG same)
  have third := fixed_head_forces_next_tail_in_triangle mag balance stage₂ stage₃ stage₁ head₂
  have head₃ : InvariantHead base z x := fun model modelMAG same => .inl (third model modelMAG same)
  have first := fixed_head_forces_next_tail_in_triangle mag balance stage₃ stage₁ stage₂ head₃
  have baseSame := class_reflexive base
  exact mag.acyclic x y (first base mag baseSame)
    (.tail (.tail (.refl y) (second base mag baseSame)) (third base mag baseSame))

theorem loyal_completion_no_directed_triangle (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) (orientationAcyclic : Acyclic circle) {x y z : V}
    (stage₁ : (completeWith base circle).directed x y)
    (stage₂ : (completeWith base circle).directed y z)
    (stage₃ : (completeWith base circle).directed z x) : False := by
  rcases stage₁.2 with fixed₁ | circ₁
  · exact no_directed_triangle_from_fixed_head mag balance stage₁ stage₂ stage₃ fixed₁.1
  rcases stage₂.2 with fixed₂ | circ₂
  · exact no_directed_triangle_from_fixed_head mag balance stage₂ stage₃ stage₁ fixed₂.1
  rcases stage₃.2 with fixed₃ | circ₃
  · exact no_directed_triangle_from_fixed_head mag balance stage₃ stage₁ stage₂ fixed₃.1
  exact orientationAcyclic circ₁.2 (.tail (.tail (.refl y) circ₂.2) circ₃.2)

theorem loyal_completion_no_almost_directed_triangle (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) {x y z : V}
    (first : (completeWith base circle).directed x y)
    (second : (completeWith base circle).directed y z)
    (finishes : Spouses (completeWith base circle) x z) : False := by
  have fixedAtX : InvariantHead base z x := finishes.elim (fun pair => pair.2.2) (fun pair => pair.2.1)
  have oldSpouse : Spouses base x z :=
    complete_spouses_are_invariant finishes base mag (class_reflexive base)
  have xz : x ≠ z := edge_endpoints_different mag (.inr (.inr oldSpouse))
  have xy := edge_endpoints_different mag first.1
  have yz := edge_endpoints_different mag second.1
  have firstFixed : InvariantTail base x y := by
    apply Classical.byContradiction
    intro notFixed
    have circleAtX : CircleAt base x y := ⟨completed_tail_is_not_invariant_head first, notFixed⟩
    exact (completed_tail_is_not_invariant_head second)
      (balance z x y xz.symm xy yz.symm fixedAtX circleAtX first.1)
  obtain ⟨member, memberMAG, sameClass, secondArrow⟩ := completed_arrow_attainable_in_class mag second
  have pair := complete_spouses_are_invariant finishes member memberMAG sameClass
  exact (memberMAG.ancestral x z pair).1
    (.tail (.tail (.refl x) (firstFixed member memberMAG sameClass)) secondArrow)

#print axioms completed_arrow_attainable_in_class
#print axioms loyal_completion_no_directed_triangle
#print axioms loyal_completion_no_almost_directed_triangle

end CtfLean.LoyalCompletionTriangles
