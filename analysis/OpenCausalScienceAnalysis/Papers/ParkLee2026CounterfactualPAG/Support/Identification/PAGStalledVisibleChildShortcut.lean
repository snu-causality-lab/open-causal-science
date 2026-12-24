import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledSelectedChildren
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantUnshieldedColliders

/-! The visible-child shortcut from supplementary Lemma 5:
a pc path leaving the child toward its penultimate collider
forces a direct edge from the original parent to that collider. -/

namespace CtfLean.PAGStalledVisibleChildShortcut

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence InvariantMarkBalance InvariantUnshieldedColliders
open InvariantDiscriminatingPrefix LoyalMAGCompletion PAGVisibleColliderTransfer
open PAGParallelPrefixPc PAGStandardAugmentation PAGRootedCompletion

variable {V : Type} {reference : Diagram V}

theorem visible_then_invisible_parent_implies_adjacency
    (referenceMAG : BaseMAG reference) {source child penultimate : V}
    (sourceChild : source ≠ child) (sourcePenultimate : source ≠ penultimate)
    (childPenultimate : child ≠ penultimate)
    (visible : InvariantVisibility reference source child)
    (pcLeaves : PcIncidence reference child false penultimate true)
    (outOfChild : ¬ InvariantHead reference penultimate child) :
    GraphAdj reference source penultimate := by
  classical
  apply Classical.byContradiction
  intro separated
  have incoming : InvariantHead reference source child :=
    fun mag valid equal => .inl (visible.1 mag valid equal)
  have tail : InvariantTail reference child penultimate := by
    intro mag valid equiv
    rcases pcLeaves.2.2.2.2 rfl mag valid equiv with directed | spouses
    · exact directed
    have collider : UnshieldedCollider mag source child penultimate :=
      ⟨sourcePenultimate, fun edge => separated ((equivalent_same_skeleton referenceMAG valid equiv
        source penultimate).mpr edge), incoming mag valid equiv,
        .inr (spouses.elim Or.inr Or.inl)⟩
    have fixedHead : InvariantHead reference penultimate child := by
      intro another anotherMAG same
      have transferred := equivalent_MAG_preserves_unshielded valid anotherMAG
        (MarkovEquivalent.trans (MarkovEquivalent.symm equiv) same) collider
      exact transferred.2.2.2
    exact (outOfChild fixedHead).elim
  exact pcLeaves.2.1 ⟨tail, source, [], by simp [sourceChild, sourcePenultimate, childPenultimate],
    separated, .edge incoming⟩

/-- On the exact standard completion, the shortcut is directed.
The same argument applies after retargeting the incoming head to
the selected representative in the penultimate bucket. -/
theorem visible_child_shortcut_is_directed_in_standard_completion
    (referenceMAG : BaseMAG reference)
    {source child penultimate : V} {circles : Diagram V}
    (valid : BaseMAG (completeWith reference circles))
    (equiv : MarkovEquivalent reference (completeWith reference circles))
    (sourceChild : source ≠ child) (sourcePenultimate : source ≠ penultimate)
    (childPenultimate : child ≠ penultimate)
    (visible : InvariantVisibility reference source child)
    (pcLeaves : PcIncidence reference child false penultimate true)
    (outOfChild : ¬ InvariantHead reference penultimate child) :
    (completeWith reference circles).directed source penultimate := by
  have adjacent := visible_then_invisible_parent_implies_adjacency referenceMAG
    sourceChild sourcePenultimate childPenultimate visible pcLeaves outOfChild
  let mag := completeWith reference circles
  have first : mag.directed source child := visible.1 mag valid equiv
  have second : mag.directed child penultimate :=
    ⟨pcLeaves.1, .inl ⟨pcLeaves.2.2.2.2 rfl, outOfChild⟩⟩
  have route : Ancestor mag.directed source penultimate := .tail (.tail (.refl _) first) second
  rcases (equivalent_same_skeleton referenceMAG valid equiv source penultimate).mp adjacent with
    directed | backwards | spouses
  · exact directed
  · exact (valid.acyclic _ _ backwards route).elim
  · exact ((valid.ancestral _ _ spouses).1 route).elim

#print axioms visible_then_invisible_parent_implies_adjacency
#print axioms visible_child_shortcut_is_directed_in_standard_completion

end CtfLean.PAGStalledVisibleChildShortcut
