import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OrdinaryProjectionAdapter
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ProjectionForbiddenWitness

/-!
An adjustment set satisfies the full-DAG graphical criterion exactly when it
satisfies the criterion on the ordinary latent projection, for observed
endpoints and observed adjustment sets.
-/

namespace NPAdjustment.ProjectionValidity

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.RestrictedBackdoorProjection
open NPAdjustment.ProjectionForbiddenWitness
open NPAdjustment.OrdinaryProjectionAdapter

variable {V : Type} {e : Rel V} {obs adj : V → Prop} {a y : V}

private def inducedDiagram (g : Diagram V) (keep : V → Prop) : Diagram V :=
  ⟨Induced g.directed keep, Induced g.bidirected keep⟩

private theorem ancestor_induced {g : Diagram V} {keep : V → Prop}
    (closed : ∀ {x z}, Ancestor g.directed x z → keep z → keep x) {x z : V}
    (path : Ancestor g.directed x z) (hz : keep z) :
    Ancestor (inducedDiagram g keep).directed x z := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih =>
      have hp := closed (.tail (.refl _) edge) hz
      exact .tail (ih hp) ⟨hp, hz, edge⟩

private theorem mark_induced {g : Diagram V} {keep : V → Prop}
    {x z : V} {i o : Bool} (step : markedEdge g x i z o) (hx : keep x) (hz : keep z) :
    markedEdge (inducedDiagram g keep) x i z o := by
  rcases step with ⟨hi, ho, edge⟩ | ⟨hi, ho, edge⟩ | ⟨hi, ho, edge⟩
  · exact .inl ⟨hi, ho, hx, hz, edge⟩
  · exact .inr (.inl ⟨hi, ho, hz, hx, edge⟩)
  · exact .inr (.inr ⟨hi, ho, edge.elim (fun h => .inl ⟨hx, hz, h⟩)
      (fun h => .inr ⟨hz, hx, h⟩)⟩)

private theorem restrict_walk {g : Diagram V} {keep : V → Prop}
    (closed : ∀ {x z}, Ancestor g.directed x z → keep z → keep x)
    (keepsAdj : ∀ z, adj z → keep z) {s t : V} {i o : Bool} {inside : List V}
    (w : MixedWalk g (ActiveAt g adj) s i t o inside)
    (hs : keep s) (ht : keep t) (keepsInside : ∀ v ∈ inside, keep v) :
    MixedWalk (inducedDiagram g keep) (ActiveAt (inducedDiagram g keep) adj) s i t o inside := by
  induction w with
  | edge mark => exact .edge (mark_induced mark hs ht)
  | @prepend x z t a i o b rest mark turn suffix ih =>
      have hz : keep z := keepsInside z List.mem_cons_self
      refine .prepend (mark_induced mark hs hz) ⟨?_, turn.2⟩
        (ih hz ht (fun v hv => keepsInside v (List.mem_cons_of_mem _ hv)))
      intro hc
      obtain ⟨c, inAdj, path⟩ := turn.1 hc
      exact ⟨c, inAdj, ancestor_induced closed path (keepsAdj c inAdj)⟩

private theorem restrict_connection {g : Diagram V} {s t : V} {keep : V → Prop}
    (closed : ∀ {x z}, Ancestor g.directed x z → keep z → keep x)
    (hs : keep s) (ht : keep t) (keepsAdj : ∀ z, adj z → keep z) (distinct : s ≠ t) :
    MConnected g adj s t ↔ MConnected (inducedDiagram g keep) adj s t := by
  constructor
  · rintro ⟨i, o, inside, w, simple⟩
    refine ⟨i, o, inside, restrict_walk closed keepsAdj w hs ht ?_, simple⟩
    intro v hv
    rcases active_interior_ancestry w hv with (toS | toT) | ⟨c, hc, toAdj⟩
    · exact closed toS hs
    · exact closed toT ht
    · exact closed toAdj (keepsAdj c hc)
  · exact map_connection (f := id) (fun p => p.2.2) (fun p => p.2.2)
      (fun _ => Iff.rfl) distinct

private theorem old_ancestor {x z : V} (h : Ancestor (Backdoor e a y) x z) :
    Ancestor e x z := by
  induction h with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih edge.1

private theorem relevant_a : Relevant e a y adj a := .inl (.refl _)

private theorem relevant_y : Relevant e a y adj y := .inr (.inl (.refl _))

private theorem relevant_adj {z : V} (h : adj z) : Relevant e a y adj z :=
  .inr (.inr ⟨z, h, .refl _⟩)

private theorem starting_observed {x z : V} (hz : obs z)
    (path : Ancestor (ProjDirected e obs) x z) : obs x := by
  induction path with
  | refl => exact hz
  | tail _ last ih => exact ih last.1

private theorem projected_relevant (ha : obs a) (hy : obs y)
    (support : ∀ v, adj v → obs v) (x : V) :
    Relevant (ProjDirected e obs) a y adj x ↔ obs x ∧ Relevant e a y adj x := by
  constructor
  · rintro (p | p | ⟨c, inAdj, p⟩)
    · exact ⟨starting_observed ha p, .inl (projected_ancestral_full p)⟩
    · exact ⟨starting_observed hy p, .inr (.inl (projected_ancestral_full p))⟩
    · exact ⟨starting_observed (support c inAdj) p,
        .inr (.inr ⟨c, inAdj, projected_ancestral_full p⟩)⟩
  · rintro ⟨hx, p | p | ⟨c, inAdj, p⟩⟩
    · exact .inl (observed_ancestral_projection hx ha p)
    · exact .inr (.inl (observed_ancestral_projection hx hy p))
    · exact .inr (.inr ⟨c, inAdj, observed_ancestral_projection hx (support c inAdj) p⟩)

private theorem tail_keeps_target {r : Rel V} {keep : V → Prop} {x z : V}
    (path : HiddenTail (Induced r keep) obs x z) (hx : keep x) : keep z := by
  induction path with
  | here => exact hx
  | prepend _ first _ ih => exact ih first.2.1

private theorem fork_keeps_target {r : Rel V} {keep : V → Prop} {apex z : V}
    (path : HiddenTail (Induced r keep) obs apex z) (hidden : ¬ obs apex) (hz : obs z) :
    keep z := by
  cases path with
  | here => exact (hidden hz).elim
  | prepend _ first last => exact tail_keeps_target last first.2.1

private theorem restricted_projection_edges (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z)
    (ha : obs a) (hy : obs y) (support : ∀ v, adj v → obs v)
    (valid : ∀ v, adj v → ¬ Forbidden e a y v) :
    projection (Induced (Backdoor e a y) (Relevant e a y adj)) obs =
      inducedDiagram (projectedBackdoor e obs a y) (Relevant (ProjDirected e obs) a y adj) := by
  have arrows : ∀ x z, ProjDirected (Induced (Backdoor e a y) (Relevant e a y adj)) obs x z ↔
      Induced (Backdoor (ProjDirected e obs) a y) (Relevant (ProjDirected e obs) a y adj) x z := by
    intro x z
    constructor
    · intro edge
      have retained := edge
      obtain ⟨hx, hz, w, first, last⟩ := edge
      have relX := first.1
      have relZ := tail_keeps_target last first.2.1
      obtain ⟨proj, keeps⟩ := (restricted_directed rank ranked ha relX relZ valid).mp retained
      refine ⟨(projected_relevant ha hy support x).mpr ⟨hx, relX⟩,
        (projected_relevant ha hy support z).mpr ⟨hz, relZ⟩, proj, ?_⟩
      exact fun h => keeps ⟨h.1, projected_ancestral_full h.2⟩
    · rintro ⟨relX, relZ, proj, keeps⟩
      obtain ⟨_, relX⟩ := (projected_relevant ha hy support x).mp relX
      obtain ⟨seenZ, relZ⟩ := (projected_relevant ha hy support z).mp relZ
      apply (restricted_directed rank ranked ha relX relZ valid).mpr
      exact ⟨proj, fun h => keeps ⟨h.1, observed_ancestral_projection seenZ hy h.2⟩⟩
  have spokes : ∀ x z, ProjBidirected (Induced (Backdoor e a y) (Relevant e a y adj)) obs x z ↔
      Induced (ProjBidirected e obs) (Relevant (ProjDirected e obs) a y adj) x z := by
    intro x z
    constructor
    · intro edge
      have retained := edge
      obtain ⟨seenX, seenZ, _, _, hidden, left, right⟩ := edge
      have relX := fork_keeps_target left hidden seenX
      have relZ := fork_keeps_target right hidden seenZ
      exact ⟨(projected_relevant ha hy support x).mpr ⟨seenX, relX⟩,
        (projected_relevant ha hy support z).mpr ⟨seenZ, relZ⟩,
        (restricted_bidirected ha relX relZ).mp retained⟩
    · rintro ⟨relX, relZ, edge⟩
      exact (restricted_bidirected ha ((projected_relevant ha hy support x).mp relX).2
        ((projected_relevant ha hy support z).mp relZ).2).mpr edge
  have de := funext (fun x => funext (fun z => propext (arrows x z)))
  have be := funext (fun x => funext (fun z => propext (spokes x z)))
  simp only [projection, inducedDiagram, projectedBackdoor, de, be]

/-- On sets that avoid full-DAG forbidden vertices, proper-backdoor
m-separation occurs in the full DAG exactly when it occurs in its ordinary
latent projection. -/
theorem proper_backdoor_separation_iff (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (support : ∀ v, adj v → obs v)
    (valid : ∀ v, adj v → ¬ Forbidden e a y v) :
    MSeparated (dag (Backdoor e a y)) adj a y ↔
      MSeparated (projectedBackdoor e obs a y) adj a y := by
  have fullClosed : ∀ {x z}, Ancestor (Backdoor e a y) x z →
      Relevant e a y adj z → Relevant e a y adj x :=
    fun path hz => relevant_ancestor_closed (old_ancestor path) hz
  have projClosed : ∀ {x z}, Ancestor (Backdoor (ProjDirected e obs) a y) x z →
      Relevant (ProjDirected e obs) a y adj z → Relevant (ProjDirected e obs) a y adj x :=
    fun path hz => relevant_ancestor_closed (old_ancestor path) hz
  have full := restrict_connection (g := dag (Backdoor e a y)) fullClosed
    (adj := adj) relevant_a relevant_y (fun _ h => relevant_adj h) different
  have proj := restrict_connection (g := projectedBackdoor e obs a y) projClosed
    (adj := adj) relevant_a relevant_y (fun _ h => relevant_adj h) different
  have outside : ¬ adj a := fun h => valid _ h (.inl rfl)
  have middle := ordinary_projection_connection_iff
    (e := Induced (Backdoor e a y) (Relevant e a y adj)) rank
      (fun step => ranked step.2.2.1) ha hy different support outside
  rw [restricted_projection_edges rank ranked ha hy support valid] at middle
  have sameFull : inducedDiagram (dag (Backdoor e a y)) (Relevant e a y adj) =
      dag (Induced (Backdoor e a y) (Relevant e a y adj)) := by
    unfold inducedDiagram dag
    congr 1
    exact funext (fun _ => funext (fun _ => propext ⟨fun h => h.2.2, False.elim⟩))
  rw [sameFull] at full
  exact not_congr (full.trans (middle.symm.trans proj.symm))

/-- Observed graphical adjustment validity is invariant under ordinary
latent projection of a ranked DAG. -/
theorem graphical_adjustment_validity_iff (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (support : ∀ v, adj v → obs v) :
    ((∀ v, adj v → ¬ Forbidden e a y v) ∧ MSeparated (dag (Backdoor e a y)) adj a y) ↔
      ((∀ v, adj v → ¬ Forbidden (ProjDirected e obs) a y v) ∧
        MSeparated (projectedBackdoor e obs a y) adj a y) := by
  constructor
  · rintro ⟨avoids, separated⟩
    exact ⟨fun v h hb => avoids v h (projected_forbidden_in_full hb),
      (proper_backdoor_separation_iff rank ranked ha hy different support avoids).mp separated⟩
  · rintro ⟨avoids, separated⟩
    have avoidsFull := projected_valid_avoids_full_forbidden rank ranked ha hy different
      support avoids separated
    exact ⟨avoidsFull,
      (proper_backdoor_separation_iff rank ranked ha hy different support avoidsFull).mpr separated⟩

#print axioms proper_backdoor_separation_iff
#print axioms graphical_adjustment_validity_iff

end NPAdjustment.ProjectionValidity
