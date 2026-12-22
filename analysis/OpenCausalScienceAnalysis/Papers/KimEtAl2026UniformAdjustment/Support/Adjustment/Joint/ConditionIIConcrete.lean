import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.GraphicalSeparationRules

/-!
# Runge's concrete construction and the one-separation criterion

Instantiates the earlier Condition II proof with explicit definitions of
the full and ancestral collider constructions. Eligibility of O_R,
ancestral collider inclusion, and nesting O_S ⊆ O_R are proved. The
observed-graph theorem still uses the supported augmented-separation
characterization and correctness of the supplied Runge candidate.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type}

def EligibleCollider (g : Diagram V) (a y x : V) : Prop :=
  Eligible g a y x ∧ (Ancestral g a y x ∨ MSeparated g (AllowedAncestral g a y) a x)

def RungeColliders (g : Diagram V) (a y : V) : V → Prop :=
  AncestralCollider g (CausalRoot g a y) (EligibleCollider g a y)

def Runge (g : Diagram V) (a y x : V) : Prop :=
  ParentCore g a y x ∨ RungeColliders g a y x ∨ ParentsOf g (RungeColliders g a y) x

theorem ancestral_colliders_included (g : Diagram V) (a y : V) :
    Subset (AncestralCollider g (CausalRoot g a y) (AllowedAncestral g a y))
      (RungeColliders g a y) := by
  rintro q ⟨hq, w, root, inside, path⟩
  exact ⟨⟨hq.1, .inl hq.2⟩, w, root, inside,
    collider_weaken path (fun _ h => ⟨h.1, .inl h.2⟩)⟩

theorem ssr_contained_in_runge (g : Diagram V) (a y : V) :
    Subset (SSR g a y) (Runge g a y) := by
  rintro q (parent | collider | ⟨child, collider, arrow⟩)
  · exact .inl parent
  · exact .inr (.inl (ancestral_colliders_included g a y collider))
  · exact .inr (.inr ⟨child, ancestral_colliders_included g a y collider, arrow⟩)

theorem eligible_parent_of_runge_collider {g : Diagram V} {a y : V} {rank : V → Nat}
    (order : Ranking g rank) {p c : V} (collider : RungeColliders g a y c) (edge : g.directed p c) :
    Eligible g a y p := by
  have eligible := collider.1.1
  refine ⟨?_, ?_⟩
  · intro eq
    subst p
    rcases collider.1.2 with ancestral | separated
    · rcases ancestral with toA | toY
      · have earlier := order edge
        have later := ancestor_rank_le order toA
        omega
      · have cRoot : CausalRoot g a y c := ⟨eligible.1, .tail (.refl a) edge, toY⟩
        exact eligible.2 c cRoot (.refl c)
    · exact separated ⟨false, true, [], .edge (.inl ⟨rfl, rfl, edge⟩),
        by simp [eligible.1.symm]⟩
  · intro w root anc
    exact eligible.2 w root (.tail anc edge)

theorem runge_is_eligible {g : Diagram V} {rank : V → Nat} (order : Ranking g rank)
    {a y x : V} (included : Runge g a y x) : Eligible g a y x := by
  rcases included with parent | collider | ⟨child, collider, edge⟩
  · exact parent.1
  · exact collider.1.1
  · exact eligible_parent_of_runge_collider order collider edge

/-- Condition II with actual O_R and SSR boundary definitions. Derived
graphical path laws supply intersection, weak union, and contraction. -/
theorem concrete_condition_ii_iff_single_separation {g : Diagram V} {a y : V}
    {rank : V → Nat} (order : Ranking g rank) {bound : Nat}
    (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (augmentation : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y) :
    OriginalII g a y (Runge g a y) (RungeColliders g a y) ↔
      SetSeparated g a (Difference (Runge g a y) (SSR g a y)) (SSR g a y) :=
  original_ii_single_separation_from_runge_validity order bounded different augmentation
    (fun _ h => runge_is_eligible order h) (fun _ h => ancestral_colliders_included g a y h)
    rungeValid (verified_graphical_rules g) (verified_graphical_contraction g)
    (verified_graphical_contraction (backdoor g a (CausalRoot g a y)))
    (ssr_contained_in_runge g a y)

#print axioms concrete_condition_ii_iff_single_separation
#print axioms runge_is_eligible

end NPAdjustment.ConditionII
