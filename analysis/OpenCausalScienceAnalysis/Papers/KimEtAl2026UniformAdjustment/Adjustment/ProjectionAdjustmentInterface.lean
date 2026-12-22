import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ProjectionValidity
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagAdjustmentCompletion
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionIICoreSeparation

/-!
The ordinary projected diagram, forbidden sets, and proper-backdoor graph
use the same vertices and edges as the Condition I and II statements.
-/
namespace NPAdjustment.ProjectionAdjustmentInterface

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.RestrictedBackdoorProjection NPAdjustment.ProjectionForbiddenWitness
open NPAdjustment.OrdinaryProjectionAdapter NPAdjustment.ProjectionValidity
open NPAdjustment.ConditionII

variable {V : Type} {e : Rel V} {obs adj : V → Prop} {a y : V}

private theorem tail_rank_le {x z : V} (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z)
    (h : HiddenTail e obs x z) : rank x ≤ rank z := by
  induction h with
  | here => exact Nat.le_refl _
  | prepend _ edge _ ih => exact Nat.le_trans (Nat.le_of_lt (ranked edge)) ih

theorem projection_ranking (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z) : Ranking (projection e obs) rank := by
  rintro x z ⟨_, _, cursor, start, rest⟩
  exact Nat.lt_of_lt_of_le (ranked start) (tail_rank_le rank ranked rest)

theorem full_ranking (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z) :
    Ranking (DagAdjustmentCompletion.dagView e) rank := by
  intro x z h
  exact ranked h

theorem backdoor_ranking (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z) :
    Ranking (DagAdjustmentCompletion.dagView (Backdoor e a y)) rank := by
  intro x z h
  exact ranked h.1

theorem backdoor_irrefl (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z) :
    ∀ x, ¬ Backdoor e a y x x :=
  fun _ edge => Nat.lt_irrefl _ (ranked edge.1)

theorem projected_mark_endpoints {x z : V} {i o : Bool}
    (h : markedEdge (projection e obs) x i z o) : obs x ∧ obs z := by
  rcases h with ⟨_, _, step⟩ | ⟨_, _, step⟩ | ⟨_, _, step | step⟩
  · exact ⟨step.1, step.2.1⟩
  · exact ⟨step.2.1, step.1⟩
  · exact ⟨step.1, step.2.1⟩
  · exact ⟨step.2.1, step.1⟩

theorem projected_walk_endpoints {x z : V} {i o : Bool} {inside : List V}
    {allowed : V → Bool → Bool → Prop}
    (h : MixedWalk (projection e obs) allowed x i z o inside) : obs x ∧ obs z := by
  induction h with
  | edge mark => exact projected_mark_endpoints mark
  | prepend mark _ _ ih => exact ⟨(projected_mark_endpoints mark).1, ih.2⟩

theorem observed_ancestry_iff {x z : V} (hx : obs x) (hz : obs z) :
    Ancestor (projection e obs).directed x z ↔ Ancestor e x z :=
  ⟨projected_ancestral_full, observed_ancestral_projection hx hz⟩

theorem observed_ancestral_iff {x : V} (hx : obs x) (ha : obs a) (hy : obs y) :
    Ancestral (projection e obs) a y x ↔ Ancestral (DagAdjustmentCompletion.dagView e) a y x :=
  or_congr (observed_ancestry_iff hx ha) (observed_ancestry_iff hx hy)

theorem observed_causal_root_iff {x : V} (hx : obs x) (ha : obs a) (hy : obs y) :
    CausalRoot (projection e obs) a y x ↔
      CausalRoot (DagAdjustmentCompletion.dagView e) a y x :=
  observed_causal_node_iff ha hy hx

theorem forbidden_complement_iff_eligible {g : Diagram V} {x : V} :
    (¬ Forbidden g.directed a y x) ↔ Eligible g a y x := by
  constructor
  · intro allowed
    exact ⟨fun same => allowed (.inl same), fun w root desc => allowed (.inr ⟨w, root, desc⟩)⟩
  · rintro ⟨different, safe⟩ (same | ⟨w, root, desc⟩)
    · exact different same
    · exact safe w root desc

private theorem backdoor_edge_iff {g : Diagram V} {rank : V → Nat}
    (order : Ranking g rank) {x z : V} :
    Backdoor g.directed a y x z ↔ (backdoor g a (CausalRoot g a y)).directed x z := by
  classical
  constructor
  · rintro ⟨edge, retained⟩
    refine ⟨edge, ?_⟩
    by_cases same : x = a
    · exact .inr (fun root => retained ⟨same, root.2.2⟩)
    · exact .inl same
  · rintro ⟨edge, different | safe⟩
    · exact ⟨edge, fun forbidden => different forbidden.1⟩
    · refine ⟨edge, ?_⟩
      rintro ⟨rfl, reaches⟩
      have different : z ≠ x := fun same => Nat.lt_irrefl _ (same ▸ order edge)
      exact safe ⟨different, .tail (.refl x) edge, reaches⟩

theorem projectedBackdoor_eq_backdoor (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z) :
    projectedBackdoor e obs a y = backdoor (projection e obs) a (CausalRoot (projection e obs) a y) := by
  have same :
      Backdoor (projection e obs).directed a y =
        (backdoor (projection e obs) a (CausalRoot (projection e obs) a y)).directed :=
    funext (fun x => funext (fun z => propext (backdoor_edge_iff (projection_ranking rank ranked))))
  change Diagram.mk (Backdoor (projection e obs).directed a y) (projection e obs).bidirected =
    Diagram.mk (backdoor (projection e obs) a (CausalRoot (projection e obs) a y)).directed
      (projection e obs).bidirected
  rw [same]

/-- Exact allowed vertices for the full-DAG terminal search. -/
def fullAllowed (e : Rel V) (obs : V → Prop) (a y : V) (v : V) : Prop :=
  obs v ∧ ¬ Forbidden e a y v

theorem fullAllowed_excludes_treatment : ¬ fullAllowed e obs a y a :=
  fun h => h.2 (.inl rfl)

theorem fullAllowed_excludes_outcome (different : a ≠ y) (causal : Ancestor e a y) :
    ¬ fullAllowed e obs a y y :=
  fun h => h.2 (.inr ⟨y, ⟨different.symm, causal, .refl y⟩, .refl y⟩)

/-- Full-DAG terminal-search validity is exactly eligibility and separation
in the same projected proper-backdoor diagram used by Conditions I and II. -/
theorem full_valid_iff_projected (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z)
    (ha : obs a) (hy : obs y) (different : a ≠ y)
    (support : ∀ v, adj v → obs v) :
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y) adj ↔
      (∀ v, adj v → Eligible (projection e obs) a y v) ∧
        MSeparated (backdoor (projection e obs) a (CausalRoot (projection e obs) a y)) adj a y := by
  have validity := graphical_adjustment_validity_iff (adj := adj) rank ranked ha hy different support
  rw [projectedBackdoor_eq_backdoor rank ranked] at validity
  constructor
  · rintro ⟨allowed, separated⟩
    obtain ⟨forb, sep⟩ := validity.mp ⟨fun _ h => (allowed h).2, separated⟩
    exact ⟨fun v h => forbidden_complement_iff_eligible.mp (forb v h), sep⟩
  · rintro ⟨eligible, separated⟩
    obtain ⟨forb, sep⟩ := validity.mpr
      ⟨fun v h => forbidden_complement_iff_eligible.mpr (eligible v h), separated⟩
    exact ⟨fun {v} h => ⟨support v h, forb v h⟩, sep⟩

#print axioms projection_ranking
#print axioms observed_ancestry_iff
#print axioms forbidden_complement_iff_eligible
#print axioms projectedBackdoor_eq_backdoor
#print axioms full_valid_iff_projected

end NPAdjustment.ProjectionAdjustmentInterface
