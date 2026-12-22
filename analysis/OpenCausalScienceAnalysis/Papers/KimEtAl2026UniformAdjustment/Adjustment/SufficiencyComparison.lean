import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionIIProof
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.SufficiencyGraph

/-! # Graph premises for the three covariance comparisons -/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation CtfLean.MActiveWalks
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

theorem final_addition_separation {rank : V → Nat} (ordering : Ranking g rank)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound) (different : a ≠ y)
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y)
    (conditionII : OriginalII g a y (Runge g a y) (RungeColliders g a y))
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    SetSeparated g a (Difference (Runge g a y) (Shared g a y z)) (Shared g a y z) := by
  classical
  let core := Core g a y (Runge g a y)
  let share := Shared g a y z
  let extra := Difference (Runge g a y) core
  have parents : Subset (ParentCore g a y) (Runge g a y) := by intro _ h; exact .inl h
  have coreRunge := core_subset_runge parents
  have rungeNoA : ¬ Runge g a y a := fun h => (runge_is_eligible ordering h).1 rfl
  have coreSeparated := verified_core_separation ordering bounded different rungeValid
    conditionII zAllowed zValid
  have coreIncluded : Subset core share := by
    intro q hq
    refine ⟨coreRunge hq, ?_⟩
    by_cases inZ : z q
    · exact .inl inZ
    · exact .inr ⟨coreRunge hq, inZ, coreSeparated q ⟨hq, inZ⟩⟩
  have before : SetSeparated g a extra core :=
    exclude_core_separation parents (verified_graphical_rules g) rungeNoA
  intro t ht linked
  obtain ⟨i, o, inside, path, _⟩ := linked
  have covered : ∀ q, share q → core q ∨ extra q := by
    intro q hq
    by_cases left : core q
    · exact .inl left
    · exact .inr ⟨hq.1, left⟩
  have target : extra t := ⟨ht.1, fun h => ht.2 (coreIncluded h)⟩
  obtain ⟨q, hq, last, inner, walk⟩ :=
    weak_union_walk (fun q h => coreIncluded (x := q) h) covered path target
  have distinct : a ≠ q := fun eq => rungeNoA (eq ▸ hq.1)
  exact before q hq ((active_walk_iff_mconnected g _ a q distinct).mp ⟨i, last, inner, walk⟩)

theorem shared_removed_partition {z : V → Prop} :
    Union (Shared g a y z) (Removed g a y z) = Enlarged g a y z := by
  classical
  funext q
  apply propext
  constructor
  · rintro (h | h)
    · exact h.2
    · exact .inl h.1
  · intro h
    by_cases inRunge : Runge g a y q
    · exact .inl ⟨inRunge, h⟩
    · rcases h with hz | added
      · exact .inr ⟨hz, inRunge⟩
      · exact (inRunge added.1).elim

theorem msep_reverse {h : Diagram V} {condition : V → Prop} {s t : V}
    (different : s ≠ t) (sep : MSeparated h condition s t) :
    MSeparated h condition t s := by
  rintro ⟨i, o, inside, walk, _⟩
  exact sep ((active_walk_iff_mconnected h _ s t different).mp
    ⟨o, i, inside.reverse, walk.reverse_active⟩)

theorem shared_backdoor_valid {rank : V → Nat} (ordering : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (plusValid : MSeparated (backdoor g a (CausalRoot g a y)) (Enlarged g a y z) a y)
    (middle : SetSeparated g y (Removed g a y z) (GivenTreatment a (Shared g a y z))) :
    MSeparated (backdoor g a (CausalRoot g a y)) (Shared g a y z) a y := by
  let h := backdoor g a (CausalRoot g a y)
  let plus := Enlarged g a y z
  let share := Shared g a y z
  let remove := Removed g a y z
  let targets := GivenTreatment a remove
  have yRoot := y_in_causal_roots different causal
  have plusAllowed := enlarged_eligible ordering zAllowed
  have plusNoA : ¬ plus a := fun h => (plusAllowed a h).1 rfl
  have disjoint : ∀ q, targets q → ¬ share q := by
    intro q member shared
    rcases member with eq | removed
    · exact plusNoA (eq ▸ shared.2)
    · exact removed.2 shared.1
  have notY : ¬ targets y := by
    intro member
    rcases member with eq | removed
    · exact different eq.symm
    · exact (zAllowed y removed.1).2 y yRoot (.refl y)
  have inBackdoor : SetSeparated h y remove (GivenTreatment a share) := by
    intro q hq linked
    exact middle q hq ((mconnected_conditioned_treatment_iff_backdoor
      (fun v hv => (plusAllowed v hv.2).2) different.symm (zAllowed q hq.1).1).mpr linked)
  have atA : CutOne (Union share targets) a = plus := by
    funext q
    apply propext
    constructor
    · rintro ⟨s | (eq | r), notA⟩
      · exact s.2
      · exact (notA eq).elim
      · exact .inl r.1
    · intro hp
      have hpart : Union share remove q := by rw [shared_removed_partition]; exact hp
      exact ⟨hpart.elim (fun hs => .inl hs) (fun hr => .inr (.inr hr)),
        fun e => plusNoA (e ▸ hp)⟩
  have atOther (q : V) :
      CutOne (Union share targets) q = CutOne (Union (GivenTreatment a share) remove) q := by
    funext v
    apply propext
    constructor
    · rintro ⟨hs | (eq | hr), hn⟩
      · exact ⟨.inl (.inr hs), hn⟩
      · exact ⟨.inl (.inl eq), hn⟩
      · exact ⟨.inr hr, hn⟩
    · rintro ⟨(eq | hs) | hr, hn⟩
      · exact ⟨.inr (.inl eq), hn⟩
      · exact ⟨.inl hs, hn⟩
      · exact ⟨.inr (.inr hr), hn⟩
  have singles : ∀ q, targets q → MSeparated h (CutOne (Union share targets) q) y q := by
    intro q member
    rcases member with eq | removed
    · change q = a at eq
      subst q
      rw [atA]
      exact msep_reverse different plusValid
    · rw [atOther]
      exact graphical_weak_union (fun hy => notY (.inr hy))
        (fun v hv joined => (disjoint v (.inr hv))
          (joined.elim (fun eq => ((zAllowed v hv.1).1 eq).elim) id)) inBackdoor removed
  exact msep_reverse different.symm (graphical_intersection notY disjoint singles a (.inl rfl))

/-- Every separation and the intermediate validity statement required by
the paper's three variance comparison steps, on the observed graph. -/
theorem graph_sufficiency_comparisons {rank : V → Nat} (ordering : Ranking g rank)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound) (different : a ≠ y)
    (causal : Ancestor g.directed a y) (conditionI : ConditionI g a y)
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y)
    (conditionII : OriginalII g a y (Runge g a y) (RungeColliders g a y))
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    SetSeparated g a (Added g a y z) z ∧
    MSeparated (backdoor g a (CausalRoot g a y)) (Enlarged g a y z) a y ∧
    SetSeparated g y (Removed g a y z) (GivenTreatment a (Shared g a y z)) ∧
    MSeparated (backdoor g a (CausalRoot g a y)) (Shared g a y z) a y ∧
    SetSeparated g a (Difference (Runge g a y) (Shared g a y z)) (Shared g a y z) := by
  have plus := enlarged_backdoor_valid ordering different causal zAllowed zValid
  have middle := middle_deletion_separation ordering different causal conditionI zAllowed zValid
  exact ⟨fun _ h => h.2.2, plus, middle, shared_backdoor_valid ordering different causal zAllowed plus middle,
    final_addition_separation ordering bounded different rungeValid conditionII zAllowed zValid⟩

#print axioms graph_sufficiency_comparisons

end NPAdjustment.ConditionII
