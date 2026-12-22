import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIIAttachment

/-!
# Runge's Condition II and one separation

The paper's two practical steps are explicit: the retained core yields an
ancestral attachment for every essential vertex, and finite graphical
intersection/weak union removes the essential-set formulation. Pure
m-separation laws and the validity of the retained core are exposed as
premises; this module does not assert that its entire graph interface
already follows from the causal adjustment model.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type}

def Eligible (g : Diagram V) (a y x : V) : Prop :=
  x ≠ a ∧ SafeVertex g (CausalRoot g a y) x

def AllowedAncestral (g : Diagram V) (a y x : V) : Prop :=
  Eligible g a y x ∧ Ancestral g a y x

def ParentCore (g : Diagram V) (a y x : V) : Prop :=
  Eligible g a y x ∧ ParentsOf g (CausalRoot g a y) x

def SSR (g : Diagram V) (a y x : V) : Prop :=
  ParentCore g a y x ∨ CollidersAndParents g (CausalRoot g a y) (AllowedAncestral g a y) x

def Essential (g : Diagram V) (a y : V) (runge : V → Prop) (x : V) : Prop :=
  runge x ∧ ¬ ParentCore g a y x ∧ MConnected g (CutOne runge x) a x

def Core (g : Diagram V) (a y : V) (runge : V → Prop) (x : V) : Prop :=
  ParentCore g a y x ∨ Essential g a y runge x

def OriginalII (g : Diagram V) (a y : V) (runge globalC : V → Prop) : Prop :=
  ∀ x, Essential g a y runge x →
    Attached g (CausalRoot g a y) (fun v => globalC v ∧ AllowedAncestral g a y v) x

theorem parent_core_ancestral {g : Diagram V} {a y x : V} (parent : ParentCore g a y x) :
    Ancestral g a y x := by
  obtain ⟨_, w, root, edge⟩ := parent
  exact .inr (ancestor_trans (.tail (.refl x) edge) root.2.2)

/-- At the proper-backdoor and validated core interface, the C_K/parent
criterion and the original graphically defined attachment condition agree. -/
theorem original_ii_iff_essential_subset_ssr {g : Diagram V} {a y : V}
    {runge globalC : V → Prop} {rank : V → Nat} (ranking : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (augmentation : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    (rungeAllowed : ∀ x, runge x → Eligible g a y x)
    (ancestralCollidersIncluded : ∀ v,
      AncestralCollider g (CausalRoot g a y) (AllowedAncestral g a y) v → globalC v)
    (coreValid : MSeparated (backdoor g a (CausalRoot g a y)) (Core g a y runge) a y)
    (retained : ∀ q, Essential g a y runge q → MConnected g (CutOne (Core g a y runge) q) a q) :
    OriginalII g a y runge globalC ↔ Subset (Essential g a y runge) (SSR g a y) := by
  constructor
  · intro original
    have coreEligible : ∀ x, Core g a y runge x → Eligible g a y x := by
      intro x inCore
      exact inCore.elim (fun h => h.1) (fun h => rungeAllowed x h.1)
    have ancestral := original_ii_implies_ancestral ranking bounded different augmentation
      (parents := ParentCore g a y) (essential := Essential g a y runge)
      (fun _ h => parent_core_ancestral h)
      (fun _ h => h.2.1.1) (fun _ h => h.2.2)
      (fun x h => (coreEligible x h).1) (fun x h => (coreEligible x h).2)
      coreValid retained original
    intro x h
    exact .inr (ancestral_attachment_is_collider_or_parent
      ⟨rungeAllowed x h.1, ancestral x h⟩ (original x h))
  · intro subset q essential
    have eligible := rungeAllowed q essential.1
    have notRoot : ¬ CausalRoot g a y q := fun h => eligible.2 q h (.refl q)
    have notRootParent : ∀ w, CausalRoot g a y w → ¬ g.directed q w := by
      intro w h edge
      exact essential.2.1 ⟨eligible, w, h, edge⟩
    have fromSSR := (subset essential).resolve_left essential.2.1
    exact collider_or_parent_has_attachment notRoot notRootParent ancestralCollidersIncluded fromSSR

def Difference (left right : V → Prop) (x : V) : Prop := left x ∧ ¬ right x

def SetSeparated (g : Diagram V) (s : V) (target condition : V → Prop) : Prop :=
  ∀ t, target t → MSeparated g condition s t

/-- The standard finite repeated-intersection and weak-union rules, stated
for arbitrary disjoint sets. The special sets of this manuscript do not
occur in either premise. -/
structure GraphicalRules (g : Diagram V) : Prop where
  intersection : ∀ (s : V) (target condition : V → Prop),
    ¬ target s → (∀ x, target x → ¬ condition x) →
    (∀ x, target x → MSeparated g (CutOne (Union condition target) x) s x) →
    SetSeparated g s target condition
  weakUnion : ∀ (s : V) (target condition : V → Prop),
    ¬ target s → (∀ x, target x → ¬ condition x) →
    SetSeparated g s target condition →
    ∀ x, target x → MSeparated g (CutOne (Union condition target) x) s x

theorem essential_subset_iff_one_separation {g : Diagram V} {a y : V} {runge : V → Prop}
    (rules : GraphicalRules g) (rungeNotA : ¬ runge a) (ssrSubset : Subset (SSR g a y) runge) :
    Subset (Essential g a y runge) (SSR g a y) ↔
      SetSeparated g a (Difference runge (SSR g a y)) (SSR g a y) := by
  let extra := Difference runge (SSR g a y)
  have disjoint : ∀ x, extra x → ¬ SSR g a y x := fun _ h => h.2
  have extraNotA : ¬ extra a := fun h => rungeNotA h.1
  have union : Union (SSR g a y) extra = runge := by
    funext v
    apply propext
    constructor
    · intro fromUnion
      exact fromUnion.elim (fun h => ssrSubset h) (fun h => h.1)
    · intro r
      by_cases belongs : SSR g a y v
      · exact .inl belongs
      · exact .inr ⟨r, belongs⟩
  constructor
  · intro essSSR
    apply rules.intersection _ _ _ extraNotA disjoint
    intro q inExtra
    rw [union]
    intro linked
    have notParent : ¬ ParentCore g a y q := fun h => inExtra.2 (.inl h)
    exact inExtra.2 (essSSR ⟨inExtra.1, notParent, linked⟩)
  · intro separated q essential
    apply Classical.byContradiction
    intro notSSR
    have wasExtra : extra q := ⟨essential.1, notSSR⟩
    have notLinked := rules.weakUnion _ _ _ extraNotA disjoint separated q wasExtra
    rw [union] at notLinked
    exact notLinked essential.2.2

/-- Manuscript Lemma II, equivalence in the observed projection. The last
step from projection to full DAG is a separate causal-projection theorem. -/
theorem original_ii_iff_one_separation {g : Diagram V} {a y : V}
    {runge globalC : V → Prop} {rank : V → Nat} (ranking : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (augmentation : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    (rungeAllowed : ∀ x, runge x → Eligible g a y x)
    (ancestralCollidersIncluded : ∀ v,
      AncestralCollider g (CausalRoot g a y) (AllowedAncestral g a y) v → globalC v)
    (coreValid : MSeparated (backdoor g a (CausalRoot g a y)) (Core g a y runge) a y)
    (retained : ∀ q, Essential g a y runge q → MConnected g (CutOne (Core g a y runge) q) a q)
    (rules : GraphicalRules g) (ssrSubset : Subset (SSR g a y) runge) :
    OriginalII g a y runge globalC ↔
      SetSeparated g a (Difference runge (SSR g a y)) (SSR g a y) :=
  (original_ii_iff_essential_subset_ssr ranking bounded different augmentation rungeAllowed
    ancestralCollidersIncluded coreValid retained).trans (essential_subset_iff_one_separation rules (fun h => (rungeAllowed a h).1 rfl) ssrSubset)

#print axioms original_ii_iff_one_separation

end NPAdjustment.ConditionII
