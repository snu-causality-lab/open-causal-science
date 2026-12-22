import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIIEquivalence

/-!
# Retaining the treatment dependence of the adjustment core

This derives the first paragraph of Lemma II from standard graphical
intersection, weak union and contraction. The supplied Runge candidate
blocks treatment and outcome in the proper-backdoor graph.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type}

def ContractionRule (g : Diagram V) : Prop :=
  ∀ (s : V) (left right condition : V → Prop),
    ¬ left s → SetSeparated g s left condition →
    SetSeparated g s right (Union condition left) →
    SetSeparated g s (Union left right) condition

def One (q x : V) : Prop := x = q

theorem union_difference_eq {left right : V → Prop}
    (subset : Subset left right) : Union left (Difference right left) = right := by
  funext x
  apply propext
  constructor
  · intro h
    exact h.elim (fun ha => subset ha) (fun hb => hb.1)
  · intro h
    by_cases k : left x
    · exact .inl k
    · exact .inr ⟨h, k⟩

theorem core_subset_runge {g : Diagram V} {a y : V} {runge : V → Prop}
    (parentsInRunge : Subset (ParentCore g a y) runge) : Subset (Core g a y runge) runge := by
  intro v hv
  exact hv.elim (fun hp => parentsInRunge hp) (fun he => he.1)

theorem exclude_core_separation {g : Diagram V} {a y : V} {runge : V → Prop}
    (parentsInRunge : Subset (ParentCore g a y) runge) (rules : GraphicalRules g)
    (rungeNotA : ¬ runge a) :
    SetSeparated g a (Difference runge (Core g a y runge)) (Core g a y runge) := by
  apply rules.intersection _ _ _ (fun h => rungeNotA h.1) (fun _ h => h.2)
  intro q belongs
  rw [union_difference_eq (core_subset_runge parentsInRunge)]
  intro connection
  have notParent : ¬ ParentCore g a y q := fun h => belongs.2 (.inl h)
  exact belongs.2 (.inr ⟨belongs.1, notParent, connection⟩)

theorem core_is_backdoor_valid {g : Diagram V} {a y : V} {runge : V → Prop}
    (parentsInRunge : Subset (ParentCore g a y) runge) (rules : GraphicalRules g)
    (rungeAllowed : ∀ x, runge x → Eligible g a y x)
    (contract : ContractionRule (backdoor g a (CausalRoot g a y)))
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) runge a y) :
    MSeparated (backdoor g a (CausalRoot g a y)) (Core g a y runge) a y := by
  let h := backdoor g a (CausalRoot g a y)
  let core := Core g a y runge
  let extra := Difference runge core
  have coreInside : Subset core runge := core_subset_runge parentsInRunge
  have notRungeA : ¬ runge a := fun h => (rungeAllowed a h).1 rfl
  have transfer : SetSeparated h a extra core := by
    intro q inExtra connected
    have eligible := rungeAllowed q inExtra.1
    have linked : MConnected g core a q :=
      (treatment_mconnected_iff_backdoor
        (fun x hx => (rungeAllowed x (coreInside hx)).2) eligible.2).mpr connected
    exact exclude_core_separation parentsInRunge rules notRungeA q inExtra linked
  have step : SetSeparated h a (One y) (Union core extra) := by
    intro q hq
    change q = y at hq
    subst q
    rw [show Union core extra = runge from union_difference_eq coreInside]
    exact rungeValid
  exact contract a extra (One y) core (fun h => notRungeA h.1) transfer step y (.inr rfl)

theorem retained_connection {g : Diagram V} {a y : V} {runge : V → Prop}
    (parentsInRunge : Subset (ParentCore g a y) runge) (rules : GraphicalRules g)
    (contract : ContractionRule g) (rungeNotA : ¬ runge a) {q : V} (essential : Essential g a y runge q) :
    MConnected g (CutOne (Core g a y runge) q) a q := by
  apply Classical.byContradiction
  intro disconnected
  let core := Core g a y runge
  let cut := CutOne core q
  let extra := Difference runge core
  let targets := Union (One q) extra
  have coreInside : Subset core runge := core_subset_runge parentsInRunge
  have qCore : core q := .inr essential
  have combined : Union cut (One q) = core := by
    funext x
    apply propext
    constructor
    · rintro (⟨h, _⟩ | eq)
      · exact h
      · change x = q at eq
        exact eq.symm ▸ qCore
    · intro h
      by_cases isQ : x = q
      · exact .inr isQ
      · exact .inl ⟨h, isQ⟩
  have start : SetSeparated g a (One q) cut := by
    intro x eq
    change x = q at eq
    subst x
    exact disconnected
  have step : SetSeparated g a extra (Union cut (One q)) := by
    rw [combined]
    exact exclude_core_separation parentsInRunge rules rungeNotA
  have qDifferent : ¬ One q a := fun h => rungeNotA (h.symm ▸ essential.1)
  have joint : SetSeparated g a targets cut := contract a (One q) extra cut qDifferent start step
  have targetsDisjoint : ∀ x, targets x → ¬ cut x := by
    intro x targ conditioned
    rcases targ with eq | surplus
    · exact conditioned.2 eq
    · exact surplus.2 conditioned.1
  have targetsNotA : ¬ targets a := fun h => h.elim qDifferent (fun e => rungeNotA e.1)
  have weaker := rules.weakUnion a targets cut targetsNotA targetsDisjoint joint q
    (show targets q from .inl rfl)
  have leaveOneOut : CutOne (Union cut targets) q = CutOne runge q := by
    funext x
    apply propext
    constructor
    · rintro ⟨caseHere, noQ⟩
      refine ⟨?_, noQ⟩
      rcases caseHere with cameCore | becameQ | inExtra
      · exact coreInside cameCore.1
      · exact (noQ becameQ).elim
      · exact inExtra.1
    · rintro ⟨inRunge, notQ⟩
      refine ⟨?_, notQ⟩
      by_cases inCore : core x
      · exact .inl ⟨inCore, notQ⟩
      · exact .inr (.inr ⟨inRunge, inCore⟩)
  rw [leaveOneOut] at weaker
  exact weaker essential.2.2

/-- Condition II, starting from the actual Runge candidate's proper-backdoor
validity instead of assuming validity or retained dependence of the core. -/
theorem original_ii_single_separation_from_runge_validity {g : Diagram V} {a y : V}
    {runge globalC : V → Prop} {rank : V → Nat} (ranking : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (augmentation : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    (rungeAllowed : ∀ x, runge x → Eligible g a y x)
    (ancestralCollidersIncluded : ∀ v,
      AncestralCollider g (CausalRoot g a y) (AllowedAncestral g a y) v → globalC v)
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) runge a y)
    (rules : GraphicalRules g)
    (contract : ContractionRule g)
    (contractBackdoor : ContractionRule (backdoor g a (CausalRoot g a y)))
    (ssrSubset : Subset (SSR g a y) runge) :
    OriginalII g a y runge globalC ↔
      SetSeparated g a (Difference runge (SSR g a y)) (SSR g a y) := by
  have parentsInRunge : Subset (ParentCore g a y) runge := by
    intro q parent
    exact ssrSubset (.inl parent)
  exact original_ii_iff_one_separation ranking bounded different augmentation
    rungeAllowed ancestralCollidersIncluded
    (core_is_backdoor_valid parentsInRunge rules rungeAllowed contractBackdoor rungeValid)
    (fun _ => retained_connection parentsInRunge rules contract (fun h => (rungeAllowed a h).1 rfl))
    rules ssrSubset

#print axioms original_ii_single_separation_from_runge_validity
#print axioms retained_connection

end NPAdjustment.ConditionII
