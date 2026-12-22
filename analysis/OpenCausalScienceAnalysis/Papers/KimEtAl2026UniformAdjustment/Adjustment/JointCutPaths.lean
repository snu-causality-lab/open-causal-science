import Mathlib.Data.Fintype.Prod
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCutReachability
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AugmentedSeparation
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks

/-! Finite decision procedures for marked and collider paths. Closure is
computed on the two incoming-arrowhead states at each vertex. -/

namespace NPAdjustment.JointCutPaths

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation CtfLean.MActiveWalks
open NPAdjustment.JointCutReachability NPAdjustment.ConditionII

variable {V : Type}
variable {g : Diagram V}

def Step (g : Diagram V) (ok : V → Bool → Bool → Prop) (u v : V × Bool) : Prop :=
  ∃ out : Bool, ok u.1 u.2 out ∧ markedEdge g u.1 out v.1 v.2

/-- The first edge supplies an incoming mark. Every later edge is a
transition whose interior check uses the stored incoming mark. -/
theorem walk_iff {K : V → Bool → Bool → Prop} {a b : V} {i o : Bool} :
    (∃ inside, MixedWalk g K a i b o inside) ↔
      ∃ first : V × Bool, markedEdge g a i first.1 first.2 ∧ Ancestor (Step g K) first (b, o) := by
  constructor
  · rintro ⟨inside, walk⟩
    induction walk with
    | edge mark => exact ⟨(_, _), mark, .refl _⟩
    | @prepend a u b i incoming outgoing o tail link turn _ ih =>
      obtain ⟨first, next, rest⟩ := ih
      exact ⟨(u, incoming), link,
        ancestor_trans (.tail (.refl _) ⟨outgoing, turn, next⟩) rest⟩
  · rintro ⟨first, link, reaches⟩
    have extend {last : V × Bool} (p : Ancestor (Step g K) first last) :
        ∃ inside, MixedWalk g K a i last.1 last.2 inside := by
      induction p with
      | refl => exact ⟨[], .edge link⟩
      | @tail u v _ edge ih =>
        obtain ⟨out, turn, final⟩ := edge
        obtain ⟨_, before⟩ := ih
        exact ⟨_, before.join turn (.edge final)⟩
    exact extend reaches

private theorem mixed_of_path {K : V → Prop} {x y : V} {i o : Bool} {inside : List V}
    (p : ColliderPath g K x i y o inside) : MixedWalk g (ColliderAt K) x i y o inside := by
  induction p with
  | single _ edge => exact .edge edge
  | prepend _ _ _ edge here _ ih => exact .prepend edge ⟨rfl, rfl, here⟩ ih

private theorem collider_of_mixed {K : V → Prop} {x y : V} {i o : Bool} {inside : List V}
    (p : MixedWalk g (ColliderAt K) x i y o inside) : ColliderWalk g K x i y o inside := by
  induction p with
  | edge edge => exact .single edge
  | prepend edge turn _ ih =>
    obtain ⟨rfl, rfl, here⟩ := turn
    exact .prepend edge here ih

theorem heads_path_iff {K : V → Prop} {a b : V} :
    (∃ inside, ColliderPath g K a true b true inside) ↔
      a ≠ b ∧ ∃ inside, MixedWalk g (ColliderAt K) a true b true inside := by
  constructor
  · rintro ⟨inside, path⟩
    have different : a ≠ b := by cases path <;> assumption
    exact ⟨different, inside, mixed_of_path path⟩
  · rintro ⟨different, inside, walk⟩
    obtain ⟨i, o, simple, path, first, last⟩ := simplify_collider_walk (collider_of_mixed walk) different
    rw [first rfl, last rfl] at path
    exact ⟨simple, path⟩

theorem augment_iff_walk {K : V → Prop} {a b : V} :
    augment g K a b ↔
      K a ∧ K b ∧ a ≠ b ∧ ∃ i o inside, MixedWalk g (ColliderAt K) a i b o inside := by
  constructor
  · rintro ⟨ha, hb, i, o, inside, path⟩
    have different : a ≠ b := by cases path <;> assumption
    exact ⟨ha, hb, different, i, o, inside, mixed_of_path path⟩
  · rintro ⟨ha, hb, different, i, o, inside, walk⟩
    obtain ⟨i', o', simple, path, _, _⟩ := simplify_collider_walk (collider_of_mixed walk) different
    exact ⟨ha, hb, i', o', simple, path⟩

variable [Fintype V] [DecidableEq V]

@[instance_reducible] def decidableMarked (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected]
    (a : V) (i : Bool) (b : V) (o : Bool) : Decidable (markedEdge g a i b o) := by
  unfold markedEdge
  infer_instance

@[instance_reducible] def decidableWalk (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected]
    (K : V → Bool → Bool → Prop) [∀ v i o, Decidable (K v i o)]
    (a : V) (i : Bool) (b : V) (o : Bool) :
    Decidable (∃ inside, MixedWalk g K a i b o inside) := by
  letI := decidableMarked g
  letI : DecidableRel (Step g K) := fun u v => by
    unfold Step
    infer_instance
  letI := decidableAncestor (Step g K)
  exact decidable_of_iff _ walk_iff.symm

@[instance_reducible] def decidableHeadsPath (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected]
    (K : V → Prop) [DecidablePred K] (a b : V) :
    Decidable (∃ inside, ColliderPath g K a true b true inside) := by
  letI : ∀ v i o, Decidable (ColliderAt K v i o) := fun v i o => by
    unfold ColliderAt
    infer_instance
  letI := decidableWalk g (ColliderAt K)
  exact decidable_of_iff _ heads_path_iff.symm

@[instance_reducible] def decidableAugment (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected]
    (K : V → Prop) [DecidablePred K] : DecidableRel (augment g K) := fun a b => by
  letI : ∀ v i o, Decidable (ColliderAt K v i o) := fun v i o => by
    unfold ColliderAt
    infer_instance
  letI := decidableWalk g (ColliderAt K)
  exact decidable_of_iff _ augment_iff_walk.symm

@[instance_reducible] def decidableActiveAt (g : Diagram V) [DecidableRel g.directed]
    (Z : V → Prop) [DecidablePred Z] (v : V) (i o : Bool) : Decidable (ActiveAt g Z v i o) := by
  letI := decidableAncestor g.directed
  unfold ActiveAt AncestorOfCondition
  infer_instance

omit [Fintype V] [DecidableEq V] in
theorem mconnected_iff_active {Z : V → Prop} {a b : V} :
    MConnected g Z a b ↔ a ≠ b ∧ ActiveWalk g Z a b := by
  constructor
  · rintro ⟨i, o, inside, path, simple⟩
    refine ⟨?_, i, o, inside, path⟩
    rintro rfl
    exact (List.nodup_cons.mp simple).1 (List.mem_append.mpr (.inr (by simp)))
  · rintro ⟨different, path⟩
    exact (active_walk_iff_mconnected g Z a b different).mp path

@[instance_reducible] def decidableSeparated (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected]
    (Z : V → Prop) [DecidablePred Z] : DecidableRel (MSeparated g Z) := fun a b => by
  letI := decidableActiveAt g Z
  letI := decidableWalk g (ActiveAt g Z)
  letI : Decidable (ActiveWalk g Z a b) := by
    unfold ActiveWalk
    infer_instance
  exact decidable_of_iff _ (not_congr mconnected_iff_active).symm

end NPAdjustment.JointCutPaths

#print axioms NPAdjustment.JointCutPaths.walk_iff
#print axioms NPAdjustment.JointCutPaths.heads_path_iff
#print axioms NPAdjustment.JointCutPaths.mconnected_iff_active
