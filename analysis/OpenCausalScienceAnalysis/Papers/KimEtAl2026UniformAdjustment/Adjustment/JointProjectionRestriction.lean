import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProjectionRoutes
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointOutcomeBoundary
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OrdinaryProjectionAdapter

namespace NPAdjustment.JointProjectionRestriction

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary
open NPAdjustment.RestrictedBackdoorProjection (HiddenTail ProjDirected ProjBidirected Induced)
open NPAdjustment.OrdinaryProjectionAdapter (dag projection)
open NPAdjustment.ProjectionForbiddenWitness (projected_ancestral_full observed_ancestral_projection)
open NPAdjustment.JointProjectionRoutes

variable {V : Type}

def inducedDiagram (g : Diagram V) (keep : V → Prop) : Diagram V :=
  ⟨Induced g.directed keep, Induced g.bidirected keep⟩

private theorem starts_observed {edge : Rel V} {observed : V → Prop} {x y : V}
    (seenTarget : observed y) (path : Ancestor (ProjDirected edge observed) x y) : observed x := by
  induction path with
  | refl => exact seenTarget
  | tail _ arrow ih => exact ih arrow.1

theorem closure_projection_iff {edge : Rel V} {observed sources selected : V → Prop} {target x : V}
    (seenSources : ∀ v, sources v → observed v) (seenTarget : observed target)
    (seenSelected : ∀ v, selected v → observed v) :
    closure (projection edge observed) sources target selected x ↔
      observed x ∧ closure (dag edge) sources target selected x := by
  constructor
  · rintro ⟨v, seed, reaches⟩
    have seen : observed v := seed.elim (seenSources v)
      (fun h => h.elim (fun eq => eq.symm ▸ seenTarget) (seenSelected v))
    exact ⟨starts_observed seen reaches, v, seed, projected_ancestral_full reaches⟩
  · rintro ⟨seenX, v, seed, reaches⟩
    have seen : observed v := seed.elim (seenSources v)
      (fun h => h.elim (fun eq => eq.symm ▸ seenTarget) (seenSelected v))
    exact ⟨v, seed, observed_ancestral_projection seenX seen reaches⟩

private theorem restricted_hidden_tail {edge : Rel V} {observed sources selected : V → Prop}
    {target x y : V} (seenSources : ∀ v, sources v → observed v)
    (tail : HiddenTail edge observed x y) (yIn : closure (dag edge) sources target selected y) :
    HiddenTail (Induced (JointGraph.Backdoor edge sources target)
      (closure (dag edge) sources target selected)) observed x y := by
  induction tail with
  | here => exact .here _
  | prepend hidden arrow later ih =>
    have vIn := closure_ancestor_closed (g := dag edge) (hidden_tail_ancestor later) yIn
    have uIn := closure_ancestor_closed (.tail (.refl _) arrow) vIn
    exact .prepend hidden ⟨uIn, vIn, arrow, fun removed => hidden (seenSources _ removed.1)⟩ (ih yIn)

private theorem hidden_tail_map {edge larger : Rel V} {observed : V → Prop} {x y : V}
    (included : Subrel edge larger) (tail : HiddenTail edge observed x y) : HiddenTail larger observed x y := by
  induction tail with
  | here => exact .here _
  | prepend hidden arrow _ ih => exact .prepend hidden (included arrow) ih

private theorem hidden_tail_end_kept {edge : Rel V} {observed keep : V → Prop} {x y : V}
    (tail : HiddenTail (Induced edge keep) observed x y) (xKept : keep x) : keep y := by
  induction tail with
  | here => exact xKept
  | prepend _ arrow _ ih => exact ih arrow.2.1

private theorem hidden_fork_end_kept {edge : Rel V} {observed keep : V → Prop} {apex endpoint : V}
    (tail : HiddenTail (Induced edge keep) observed apex endpoint)
    (hidden : ¬ observed apex) (seen : observed endpoint) : keep endpoint := by
  cases tail with
  | here => exact (hidden seen).elim
  | prepend _ arrow route => exact hidden_tail_end_kept route arrow.2.1

private theorem projected_root_of_deleted_start {edge : Rel V} {observed sources base selected : V → Prop}
    {target x u z : V} (irrefl : ∀ v, ¬ edge v v) (different : ¬ sources target)
    (priorValid : valid (dag edge) sources target base)
    (seenSources : ∀ v, sources v → observed v) (seenTarget : observed target)
    (selectedAllowed : ∀ v, selected v → allowed (dag edge) sources target v)
    (start : edge x u) (deleted : sources x ∧ ¬ sources u ∧ JointGraph.UntreatedPath edge sources u target)
    (tail : HiddenTail edge observed u z) (seenZ : observed z)
    (relevant : closure (dag edge) sources target selected z) :
    ¬ sources z ∧ JointGraph.UntreatedPath (ProjDirected edge observed) sources z target := by
  have root : roots (dag edge) sources target u :=
    ⟨deleted.2.1, x, u, deleted.1, start, deleted.2.1, .refl u, deleted.2.2⟩
  have noTreatment (v : V) (descends : Ancestor edge u v) : ¬ sources v := fun hv =>
    no_treated_descendant_of_root irrefl different priorValid root hv descends
  have uz := hidden_tail_ancestor tail
  obtain ⟨v, seed | seed | seed, onward⟩ := relevant
  · exact (noTreatment v (ancestor_trans uz onward) seed).elim
  · subst v
    have zRoot := causal_of_descendant_ancestor root noTreatment uz onward
    refine ⟨noTreatment z uz, (untreated_ancestral_projection_iff seenSources seenZ seenTarget).mpr ?_⟩
    rcases zRoot with ⟨_, _, _, _, _, _, _, last⟩
    exact last
  · exact (selectedAllowed v seed (.inr ⟨u, root, ancestor_trans uz onward⟩)).elim

private theorem restricted_directed_iff {edge : Rel V} {observed sources base selected : V → Prop}
    {target x z : V} (irrefl : ∀ v, ¬ edge v v) (different : ¬ sources target)
    (priorValid : valid (dag edge) sources target base)
    (seenSources : ∀ v, sources v → observed v) (seenTarget : observed target)
    (seenSelected : ∀ v, selected v → observed v)
    (selectedAllowed : ∀ v, selected v → allowed (dag edge) sources target v) :
    ProjDirected (Induced (JointGraph.Backdoor edge sources target)
        (closure (dag edge) sources target selected)) observed x z ↔
      Induced (properBackdoor (projection edge observed) sources target).directed
        (closure (projection edge observed) sources target selected) x z := by
  let relevant := closure (dag edge) sources target selected
  constructor
  · rintro ⟨seenX, seenZ, u, head, tail⟩
    have xIn := (closure_projection_iff seenSources seenTarget seenSelected).mpr ⟨seenX, head.1⟩
    have zIn := (closure_projection_iff seenSources seenTarget seenSelected).mpr
      ⟨seenZ, hidden_tail_end_kept tail head.2.1⟩
    have tailFull : HiddenTail edge observed u z := hidden_tail_map (fun {_ _} arrow => arrow.2.2.1) tail
    refine ⟨xIn, zIn, ⟨seenX, seenZ, u, head.2.2.1, tailFull⟩, ?_⟩
    rintro ⟨ha, zNotSource, toTarget⟩
    exact head.2.2.2 ⟨ha, hidden_start_untreated seenSources zNotSource tailFull,
      ancestor_trans (hidden_tail_untreated seenSources zNotSource tailFull)
        ((untreated_ancestral_projection_iff seenSources seenZ seenTarget).mp toTarget)⟩
  · rintro ⟨xIn, zIn, ⟨seenX, seenZ, u, head, tail⟩, kept⟩
    have xFull : relevant x := ((closure_projection_iff seenSources seenTarget seenSelected).mp xIn).2
    have zFull : relevant z := ((closure_projection_iff seenSources seenTarget seenSelected).mp zIn).2
    have uFull := closure_ancestor_closed (g := dag edge) (hidden_tail_ancestor tail) zFull
    refine ⟨seenX, seenZ, u, ⟨xFull, uFull, head, ?_⟩, restricted_hidden_tail seenSources tail zFull⟩
    intro removed
    have projected := projected_root_of_deleted_start irrefl different priorValid seenSources seenTarget
      selectedAllowed head removed tail seenZ zFull
    exact kept ⟨removed.1, projected⟩

private theorem restricted_bidirected_iff {edge : Rel V} {observed sources selected : V → Prop}
    {target x z : V} (seenSources : ∀ v, sources v → observed v) (seenTarget : observed target)
    (seenSelected : ∀ v, selected v → observed v) :
    ProjBidirected (Induced (JointGraph.Backdoor edge sources target)
        (closure (dag edge) sources target selected)) observed x z ↔
      Induced (projection edge observed).bidirected (closure (projection edge observed) sources target selected) x z := by
  constructor
  · rintro ⟨seenX, seenZ, ne, u, hidden, left, right⟩
    exact ⟨(closure_projection_iff seenSources seenTarget seenSelected).mpr ⟨seenX, hidden_fork_end_kept left hidden seenX⟩,
      (closure_projection_iff seenSources seenTarget seenSelected).mpr
        ⟨seenZ, hidden_fork_end_kept right hidden seenZ⟩,
      seenX, seenZ, ne, u, hidden, hidden_tail_map (fun {_ _} arrow => arrow.2.2.1) left,
      hidden_tail_map (fun {_ _} arrow => arrow.2.2.1) right⟩
  · rintro ⟨xIn, zIn, seenX, seenZ, ne, u, hidden, left, right⟩
    exact ⟨seenX, seenZ, ne, u, hidden,
      restricted_hidden_tail seenSources left ((closure_projection_iff seenSources seenTarget seenSelected).mp xIn).2,
      restricted_hidden_tail seenSources right ((closure_projection_iff seenSources seenTarget seenSelected).mp zIn).2⟩

/-- Within the relevant ancestors of all treatments, the target and an
allowed adjustment set, proper back-door deletion commutes with ordinary
latent projection. Prior joint adjustability rules out any proper causal
vertex with a treatment descendant. -/
theorem restricted_projection_eq {edge : Rel V} {observed sources base selected : V → Prop}
    {target : V} (irrefl : ∀ v, ¬ edge v v) (different : ¬ sources target)
    (priorValid : valid (dag edge) sources target base)
    (seenSources : ∀ v, sources v → observed v) (seenTarget : observed target)
    (seenSelected : ∀ v, selected v → observed v)
    (selectedAllowed : ∀ v, selected v → allowed (dag edge) sources target v) :
    projection (Induced (JointGraph.Backdoor edge sources target)
      (closure (dag edge) sources target selected)) observed =
      inducedDiagram (properBackdoor (projection edge observed) sources target)
        (closure (projection edge observed) sources target selected) := by
  have directed := funext (fun x => funext (fun z => propext (restricted_directed_iff (x := x) (z := z)
    irrefl different priorValid seenSources seenTarget seenSelected selectedAllowed)))
  have bidirected := funext (fun x => funext (fun z => propext
    (restricted_bidirected_iff (edge := edge) (x := x) (z := z) seenSources seenTarget seenSelected)))
  simp only [projection, inducedDiagram, directed, bidirected] <;> rfl

end NPAdjustment.JointProjectionRestriction

#print axioms NPAdjustment.JointProjectionRestriction.closure_projection_iff
#print axioms NPAdjustment.JointProjectionRestriction.restricted_projection_eq
