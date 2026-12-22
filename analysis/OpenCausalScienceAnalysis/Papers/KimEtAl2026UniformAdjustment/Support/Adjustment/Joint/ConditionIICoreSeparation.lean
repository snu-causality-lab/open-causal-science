import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIIConcrete

/-!
# Condition II separates the retained core after any valid adjustment

This verifies the last assertion of the revised Lemma II in the observed
projection. The proof uses the enlarged ancestral proper-backdoor graph
An(A,Y,Z), routes every retained member to a causal root, and derives a
contradiction with the assumed validity of Z.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

theorem concrete_essential_ancestral {rank : V → Nat} (ordering : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (augmented : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y)
    (original : OriginalII g a y (Runge g a y) (RungeColliders g a y)) :
    ∀ q, Essential g a y (Runge g a y) q → Ancestral g a y q := by
  let runge := Runge g a y
  have parentsInRunge : Subset (ParentCore g a y) runge := by intro _ h; exact .inl h
  have eligible : ∀ q, runge q → Eligible g a y q := fun _ h => runge_is_eligible ordering h
  have noA : ¬ runge a := fun h => (eligible a h).1 rfl
  have eligibleCore : ∀ q, Core g a y runge q → Eligible g a y q :=
    fun q h => eligible q (core_subset_runge parentsInRunge h)
  exact original_ii_implies_ancestral ordering bounded different augmented
    (parents := ParentCore g a y) (essential := Essential g a y runge)
    (fun _ h => parent_core_ancestral h) (fun _ h => h.2.1.1) (fun _ h => h.2.2)
    (fun q h => (eligibleCore q h).1) (fun q h => (eligibleCore q h).2)
    (core_is_backdoor_valid parentsInRunge (verified_graphical_rules g) eligible
      (verified_graphical_contraction _) rungeValid)
    (fun _ => retained_connection parentsInRunge (verified_graphical_rules g)
      (verified_graphical_contraction g) noA) original

theorem core_augmented_attachment {rank : V → Nat} (ordering : Ranking g rank)
    {z : V → Prop} {q : V} (essentialAncestral : ∀ o, Essential g a y (Runge g a y) o → Ancestral g a y o)
    (original : OriginalII g a y (Runge g a y) (RungeColliders g a y))
    (core : Core g a y (Runge g a y) q) :
    ∃ w, CausalRoot g a y w ∧ augment (backdoor g a (CausalRoot g a y))
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y z) q w := by
  let h := backdoor g a (CausalRoot g a y)
  let within := AncestorClosure h a y z
  rcases core with parent | essential
  · have qIn : within q := ancestral_in_backdoor_closure (parent_core_ancestral parent)
    obtain ⟨eligible, w, root, edge⟩ := parent
    have wIn : within w := ancestral_in_backdoor_closure (.inr root.2.2)
    have notEq : q ≠ w := fun eq => eligible.2 w root (eq.symm ▸ Ancestor.refl w)
    have marks : markedEdge h q false w true :=
      .inl ⟨rfl, rfl, edge, .inl eligible.1⟩
    exact ⟨w, root, qIn, wIn, false, true, [], .single notEq marks⟩
  · have qIn : within q := ancestral_in_backdoor_closure (essentialAncestral q essential)
    have qEligible : Eligible g a y q := runge_is_eligible ordering essential.1
    obtain ⟨w, root, i, inside, attach, _⟩ := original q essential
    have wIn : within w := ancestral_in_backdoor_closure (.inr root.2.2)
    have different := different_of_collider attach
    have inBackdoor := collider_walk_to_backdoor (a := a) (roots := CausalRoot g a y)
      (ColliderPath.walk attach) qEligible.1 root.1 (fun _ hx => hx.2.1.1)
    have inAncestralGraph : ColliderWalk h within q i w true inside :=
      collider_walk_weaken inBackdoor (fun _ hx => ancestral_in_backdoor_closure hx.2.2)
    obtain ⟨first, last, interior, path, _, _⟩ := simplify_collider_walk inAncestralGraph different
    exact ⟨w, root, qIn, wIn, first, last, interior, path⟩

/-- Lemma II's retained-core separation statement under the same graph
interface as the concrete one-separation equivalence. -/
theorem original_ii_core_separation {rank : V → Nat} (ordering : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (augmented : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y)
    (original : OriginalII g a y (Runge g a y) (RungeColliders g a y))
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    SetSeparated g a (Difference (Core g a y (Runge g a y)) z) z := by
  intro q hq connected
  let h := backdoor g a (CausalRoot g a y)
  let within := AncestorClosure h a y z
  have essentialAnc := concrete_essential_ancestral ordering bounded different augmented rungeValid original
  have qAnc : Ancestral g a y q :=
    hq.1.elim (fun h => parent_core_ancestral h) (fun e => essentialAnc q e)
  have qIn : within q := ancestral_in_backdoor_closure qAnc
  have qEligible := runge_is_eligible ordering
    (core_subset_runge (runge := Runge g a y) (by intro v p; exact .inl p) hq.1)
  have zNoA : ¬ z a := fun ha => (zAllowed a ha).1 rfl
  have inBackdoor : MConnected h z a q :=
    (treatment_mconnected_iff_backdoor (fun v hv => (zAllowed v hv).2) qEligible.2).mp connected
  have small := (augmented a q z qEligible.1.symm zNoA hq.2).mp inBackdoor
  have reachesQ : Reach (avoiding (augment h within) z) a q := by
    apply Reach.inclusion _ small
    intro s t edge
    refine ⟨edge.1, edge.2.1, augment_mono ?_ edge.2.2⟩
    intro v belong
    obtain ⟨u, seed, route⟩ := belong
    rcases seed with hA | hQ | hz
    · exact ⟨u, .inl hA, route⟩
    · have qClosure : within u := hQ.symm ▸ qIn
      obtain ⟨endPoint, endSeed, later⟩ := qClosure
      exact ⟨endPoint, endSeed, ancestor_trans route later⟩
    · exact ⟨u, .inr (.inr hz), route⟩
  obtain ⟨w, root, attachment⟩ := core_augmented_attachment ordering (z := z) essentialAnc original hq.1
  have wOutside : ¬ z w := fun hw => (zAllowed w hw).2 w root (.refl w)
  have yRoot : CausalRoot g a y y :=
    ⟨different.symm, ancestor_trans root.2.1 root.2.2, .refl y⟩
  have yOutside : ¬ z y := fun hy => (zAllowed y hy).2 y yRoot (.refl y)
  have reachesW : Reach (avoiding (augment h within) z) a w :=
    .step reachesQ (.inl ⟨hq.2, wOutside, attachment⟩)
  have reachesY := reachesW.append
    (root_reaches_outcome_avoiding_core ordering (fun v hv => (zAllowed v hv).2) root)
  exact zValid ((augmented a y z different zNoA yOutside).mpr reachesY)

#print axioms original_ii_core_separation

end NPAdjustment.ConditionII
