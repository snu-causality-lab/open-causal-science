import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProjectionRestriction

namespace NPAdjustment.JointProjectionValidity

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary
open NPAdjustment.RestrictedBackdoorProjection (HiddenTail ProjDirected ProjBidirected Induced)
open NPAdjustment.OrdinaryProjectionAdapter (dag projection ordinary_projection_connection_iff map_connection)
open NPAdjustment.ProjectionForbiddenWitness (projected_ancestral_full observed_ancestral_projection)
open NPAdjustment.JointProjectionRestriction NPAdjustment.JointProjectionRoutes

variable {V : Type}

private theorem induced_ancestor {g : Diagram V} {keep : V → Prop} {x y : V}
    (closed : ∀ {u v}, Ancestor g.directed u v → keep v → keep u)
    (route : Ancestor g.directed x y) (yKept : keep y) : Ancestor (inducedDiagram g keep).directed x y := by
  induction route with
  | refl => exact .refl _
  | tail _ e ih =>
    have earlier := closed (.tail (.refl _) e) yKept
    exact .tail (ih earlier) ⟨earlier, yKept, e⟩

private theorem induced_mark {g : Diagram V} {keep : V → Prop} {x y : V} {i o : Bool}
    (mark : markedEdge g x i y o) (xKept : keep x) (yKept : keep y) :
    markedEdge (inducedDiagram g keep) x i y o := by
  rcases mark with ⟨hi, ho, e⟩ | ⟨hi, ho, e⟩ | ⟨hi, ho, e | e⟩
  · exact .inl ⟨hi, ho, xKept, yKept, e⟩
  · exact .inr (.inl ⟨hi, ho, yKept, xKept, e⟩)
  · exact .inr (.inr ⟨hi, ho, .inl ⟨xKept, yKept, e⟩⟩)
  · exact .inr (.inr ⟨hi, ho, .inr ⟨yKept, xKept, e⟩⟩)

private theorem induced_walk {g : Diagram V} {keep selected : V → Prop} {x y : V} {i o : Bool}
    {inside : List V} (closed : ∀ {u v}, Ancestor g.directed u v → keep v → keep u)
    (selectedKept : ∀ v, selected v → keep v) (walk : MixedWalk g (ActiveAt g selected) x i y o inside)
    (xKept : keep x) (yKept : keep y) (interiorKept : ∀ v ∈ inside, keep v) :
    MixedWalk (inducedDiagram g keep) (ActiveAt (inducedDiagram g keep) selected) x i y o inside := by
  induction walk with
  | edge mark => exact .edge (induced_mark mark xKept yKept)
  | @prepend x z y i into outward o rest mark turn _ ih =>
    have zKept := interiorKept z List.mem_cons_self
    refine .prepend (induced_mark mark xKept zKept) ⟨?_, turn.2⟩
      (ih zKept yKept (fun v hv => interiorKept v (List.mem_cons_of_mem _ hv)))
    intro heads
    obtain ⟨u, hu, reaches⟩ := turn.1 heads
    exact ⟨u, hu, induced_ancestor closed reaches (selectedKept u hu)⟩

private theorem induced_connection_iff {g : Diagram V} {keep selected : V → Prop} {x y : V}
    (closed : ∀ {u v}, Ancestor g.directed u v → keep v → keep u)
    (selectedKept : ∀ v, selected v → keep v) (xKept : keep x) (yKept : keep y) (ne : x ≠ y) :
    MConnected g selected x y ↔ MConnected (inducedDiagram g keep) selected x y := by
  constructor
  · rintro ⟨i, o, inside, walk, distinct⟩
    refine ⟨i, o, inside, induced_walk closed selectedKept walk xKept yKept ?_, distinct⟩
    intro v member
    rcases active_interior_ancestry walk member with (reaches | reaches) | ⟨u, hu, reaches⟩
    · exact closed reaches xKept
    · exact closed reaches yKept
    · exact closed reaches (selectedKept u hu)
  · exact map_connection (f := id) (fun e => e.2.2) (fun e => e.2.2) (fun _ => Iff.rfl) ne

/-- The joint graphical separation test survives projection for any observed
candidate avoiding the full forbidden set, given one valid full adjustment. -/
theorem proper_backdoor_separation_iff {edge : Rel V} {observed sources base selected : V → Prop}
    {target : V} (rank : V → Nat) (ranked : ∀ {x y}, edge x y → rank x < rank y)
    (different : ¬ sources target) (priorValid : valid (dag edge) sources target base)
    (seenSources : ∀ v, sources v → observed v) (seenTarget : observed target)
    (seenSelected : ∀ v, selected v → observed v)
    (selectedAllowed : ∀ v, selected v → allowed (dag edge) sources target v) :
    separated (properBackdoor (dag edge) sources target) sources target selected ↔
      separated (properBackdoor (projection edge observed) sources target) sources target selected := by
  let hFull := properBackdoor (dag edge) sources target
  let hProj := properBackdoor (projection edge observed) sources target
  let keepFull := closure (dag edge) sources target selected
  let keepProj := closure (projection edge observed) sources target selected
  have fullClosed : ∀ {u v}, Ancestor hFull.directed u v → keepFull v → keepFull u :=
    fun reaches => closure_ancestor_closed (JointCanonicalAdjustment.ancestor_to_original reaches)
  have projClosed : ∀ {u v}, Ancestor hProj.directed u v → keepProj v → keepProj u :=
    fun reaches => closure_ancestor_closed (JointCanonicalAdjustment.ancestor_to_original reaches)
  have restricted := restricted_projection_eq (fun v e => Nat.lt_irrefl (rank v) (ranked e)) different
    priorValid seenSources seenTarget seenSelected selectedAllowed
  have sameFull : inducedDiagram hFull keepFull = dag (Induced hFull.directed keepFull) := by
    unfold inducedDiagram hFull dag properBackdoor JointCanonicalAdjustment.properBackdoor
    congr 1
    exact funext (fun _ => funext (fun _ => propext ⟨fun h => h.2.2, False.elim⟩))
  have pair (a : V) (ha : sources a) : MSeparated hFull selected a target ↔ MSeparated hProj selected a target := by
    have ne : a ≠ target := fun equal => different (equal ▸ ha)
    have full := induced_connection_iff (g := hFull) fullClosed
      (fun v hz => ⟨v, .inr (.inr hz), .refl _⟩) ⟨a, .inl ha, .refl _⟩
      ⟨target, .inr (.inl rfl), .refl _⟩ ne
    have proj := induced_connection_iff (g := hProj) projClosed
      (fun v hz => ⟨v, .inr (.inr hz), .refl _⟩) ⟨a, .inl ha, .refl _⟩
      ⟨target, .inr (.inl rfl), .refl _⟩ ne
    have middle := ordinary_projection_connection_iff (e := Induced hFull.directed keepFull)
      rank (fun e => ranked e.2.2.1) (seenSources a ha) seenTarget ne seenSelected
      (fun hz => source_outside_allowed ha (selectedAllowed a hz))
    change projection (Induced hFull.directed keepFull) observed = inducedDiagram hProj keepProj at restricted
    rw [sameFull] at full
    rw [restricted] at middle
    exact not_congr (full.trans (middle.symm.trans proj.symm))
  exact ⟨fun hf a ha => (pair a ha).mp (hf a ha), fun hp a ha => (pair a ha).mpr (hp a ha)⟩

end NPAdjustment.JointProjectionValidity

#print axioms NPAdjustment.JointProjectionValidity.proper_backdoor_separation_iff
