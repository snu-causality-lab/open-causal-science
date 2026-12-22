import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.SufficiencyComparison
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ProjectionAdjustmentInterface

/-! # Full-DAG separation for the observed adjustment comparisons -/

namespace NPAdjustment.FullDAGSufficiency

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII
open NPAdjustment.RestrictedBackdoorProjection NPAdjustment.OrdinaryProjectionAdapter
open NPAdjustment.ProjectionAdjustmentInterface

variable {V : Type} {e : Rel V} {obs : V → Prop} {a y : V}

private theorem observed_marked_edge {x t : V} {i o : Bool}
    (mark : markedEdge (projection e obs) x i t o) : obs x ∧ obs t := by
  rcases mark with ⟨_, _, direct⟩ | ⟨_, _, reverse⟩ | ⟨_, _, forward | backward⟩
  · exact ⟨direct.1, direct.2.1⟩
  · exact ⟨reverse.2.1, reverse.1⟩
  · exact ⟨forward.1, forward.2.1⟩
  · exact ⟨backward.2.1, backward.1⟩

theorem runge_projected_support : ∀ v, Runge (projection e obs) a y v → obs v := by
  intro v inRunge
  rcases inRunge with ⟨_, _, _, edge⟩ | ⟨_, _, _, _, path⟩ | ⟨_, _, edge⟩
  · exact edge.1
  · cases path with
    | single _ mark => exact (observed_marked_edge mark).1
    | prepend _ _ _ mark _ _ => exact (observed_marked_edge mark).1
  · exact edge.1

theorem observed_set_separation_iff_full_dag {s : V} {condition target : V → Prop}
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    (hs : obs s) (targets : ∀ v, target v → obs v) (notTarget : ¬ target s)
    (given : ∀ v, condition v → obs v) (outside : ¬ condition s) :
    SetSeparated (projection e obs) s target condition ↔
      SetSeparated (dag e) s target condition := by
  constructor
  · intro sep x hx linked
    have distinct : s ≠ x := fun eq => notTarget (eq ▸ hx)
    exact sep x hx ((ordinary_projection_connection_iff rank ranked hs (targets x hx)
      distinct given outside).mpr linked)
  · intro sep x hx linked
    have distinct : s ≠ x := fun eq => notTarget (eq ▸ hx)
    exact sep x hx ((ordinary_projection_connection_iff rank ranked hs (targets x hx)
      distinct given outside).mp linked)

theorem condition_ii_iff_full_dag_separation
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y)
    (rungeValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) (Runge (projection e obs) a y)) :
    let g := projection e obs
    OriginalII g a y (Runge g a y) (RungeColliders g a y) ↔
      SetSeparated (dag e) a (Difference (Runge g a y) (SSR g a y)) (SSR g a y) := by
  let g := projection e obs
  have order : Ranking g rank := projection_ranking rank ranked
  have rAllowed : ∀ v, Runge g a y v → Eligible g a y v := fun _ h => runge_is_eligible order h
  have rNoA : ¬ Runge g a y a := fun h => (rAllowed a h).1 rfl
  have rValid := (full_valid_iff_projected rank ranked ha hy different runge_projected_support).mp rungeValid
  have observed := verified_condition_ii_iff_single_separation order bounded different rValid.2
  have transfer := observed_set_separation_iff_full_dag rank ranked ha
    (target := Difference (Runge g a y) (SSR g a y)) (condition := SSR g a y)
    (fun v h => runge_projected_support v h.1) (fun h => rNoA h.1)
    (fun v h => runge_projected_support v (ssr_contained_in_runge g a y h))
    (fun h => rNoA (ssr_contained_in_runge g a y h))
  exact observed.trans transfer

theorem full_dag_graph_sufficiency_comparisons
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    (rungeValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) (Runge (projection e obs) a y))
    (conditionI : ConditionI (projection e obs) a y)
    (conditionII : OriginalII (projection e obs) a y (Runge (projection e obs) a y)
      (RungeColliders (projection e obs) a y))
    {z : V → Prop} (zValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) z) :
    let g := projection e obs
    SetSeparated (dag e) a (Added g a y z) z ∧
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y) (Enlarged g a y z) ∧
    SetSeparated (dag e) y (Removed g a y z) (GivenTreatment a (Shared g a y z)) ∧
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y) (Shared g a y z) ∧
    SetSeparated (dag e) a (Difference (Runge g a y) (Shared g a y z)) (Shared g a y z) := by
  let g := projection e obs
  have order : Ranking g rank := projection_ranking rank ranked
  have projectedCause := (observed_ancestry_iff ha hy).mpr causal
  have rAllowed : ∀ v, Runge g a y v → Eligible g a y v := fun _ h => runge_is_eligible order h
  have rNoA : ¬ Runge g a y a := fun h => (rAllowed a h).1 rfl
  have rValid := (full_valid_iff_projected rank ranked ha hy different runge_projected_support).mp rungeValid
  have zSupport : ∀ v, z v → obs v := fun _ h => (zValid.1 h).1
  have zp := (full_valid_iff_projected rank ranked ha hy different zSupport).mp zValid
  have zNoA : ¬ z a := fun h => (zp.1 a h).1 rfl
  have zNoY : ¬ z y := fun h => (zp.1 y h).2 y (y_in_causal_roots different projectedCause) (.refl y)
  have plusAllowed := enlarged_eligible order zp.1
  have plusSupport : ∀ v, Enlarged g a y z v → obs v := by
    intro v h
    exact h.elim (zSupport v) (fun ha => runge_projected_support v ha.1)
  have shareSupport : ∀ v, Shared g a y z v → obs v := fun v h => runge_projected_support v h.1
  have middleSupport : ∀ v, GivenTreatment a (Shared g a y z) v → obs v := by
    intro v h
    exact h.elim (fun eq => eq.symm ▸ ha) (shareSupport v)
  have yNotMiddle : ¬ GivenTreatment a (Shared g a y z) y := by
    intro h
    exact h.elim (fun eq => different eq.symm)
      (fun hs => (plusAllowed y hs.2).2 y (y_in_causal_roots different projectedCause) (.refl y))
  obtain ⟨first, plusSep, middle, shareSep, last⟩ := graph_sufficiency_comparisons order bounded
    different projectedCause conditionI rValid.2 conditionII zp.1 zp.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (observed_set_separation_iff_full_dag rank ranked ha
      (fun v hv => runge_projected_support v hv.1) (fun h => rNoA h.1) zSupport zNoA).mp first
  · exact (full_valid_iff_projected rank ranked ha hy different plusSupport).mpr ⟨plusAllowed, plusSep⟩
  · exact (observed_set_separation_iff_full_dag rank ranked hy
      (fun v hv => zSupport v hv.1) (fun h => zNoY h.1) middleSupport yNotMiddle).mp middle
  · exact (full_valid_iff_projected rank ranked ha hy different shareSupport).mpr
      ⟨fun _ h => rAllowed _ h.1, shareSep⟩
  · exact (observed_set_separation_iff_full_dag rank ranked ha
      (fun v hv => runge_projected_support v hv.1) (fun h => rNoA h.1) shareSupport
      (fun h => rNoA h.1)).mp last

#print axioms condition_ii_iff_full_dag_separation
#print axioms full_dag_graph_sufficiency_comparisons

end NPAdjustment.FullDAGSufficiency
