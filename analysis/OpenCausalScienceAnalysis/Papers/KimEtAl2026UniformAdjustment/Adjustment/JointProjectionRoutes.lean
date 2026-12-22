import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ProjectionForbiddenWitness
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointCanonicalAdjustment

namespace NPAdjustment.JointProjectionRoutes

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.RestrictedBackdoorProjection NPAdjustment.ProjectionForbiddenWitness
open NPAdjustment.JointCanonicalAdjustment (ancestor_map)

variable {V : Type}

def guarded (edge : Rel V) (fromOK toOK : V → Prop) : Rel V :=
  fun x y => edge x y ∧ fromOK x ∧ toOK y

private theorem hidden_tail_map {edge larger : Rel V} {observed : V → Prop} {x y : V}
    (included : Subrel edge larger) (path : HiddenTail edge observed x y) : HiddenTail larger observed x y := by
  induction path with
  | here => exact .here _
  | prepend hidden e _ ih => exact .prepend hidden (included e) ih

private theorem hidden_tail_start {edge : Rel V} {observed guard : V → Prop} {x y : V}
    (hiddenGuard : ∀ v, ¬ observed v → guard v) (targetGuard : guard y)
    (path : HiddenTail edge observed x y) : guard x := by
  cases path with
  | here => exact targetGuard
  | prepend hidden _ _ => exact hiddenGuard _ hidden

private theorem hidden_tail_target_guarded {edge : Rel V} {observed fromOK toOK : V → Prop} {x y : V}
    (startGuard : toOK x) (path : HiddenTail (guarded edge fromOK toOK) observed x y) : toOK y := by
  induction path with
  | here => exact startGuard
  | prepend _ e _ ih => exact ih e.2.2

private theorem guard_hidden_tail {edge : Rel V} {observed fromOK toOK : V → Prop} {x y : V}
    (hiddenFrom : ∀ v, ¬ observed v → fromOK v) (hiddenTo : ∀ v, ¬ observed v → toOK v)
    (endGuard : toOK y) (path : HiddenTail edge observed x y) : HiddenTail (guarded edge fromOK toOK) observed x y := by
  induction path with
  | here => exact .here _
  | prepend hidden edge next ih =>
    exact .prepend hidden ⟨edge, hiddenFrom _ hidden, hidden_tail_start hiddenTo endGuard next⟩ (ih endGuard)

/-- Guards vacuous on hidden vertices commute with ordinary directed projection. -/
theorem guarded_projection_iff {edge : Rel V} {observed fromOK toOK : V → Prop}
    (hiddenFrom : ∀ v, ¬ observed v → fromOK v) (hiddenTo : ∀ v, ¬ observed v → toOK v) {x y : V} :
    ProjDirected (guarded edge fromOK toOK) observed x y ↔ guarded (ProjDirected edge observed) fromOK toOK x y := by
  constructor
  · rintro ⟨hx, hy, u, e, tail⟩
    exact ⟨⟨hx, hy, u, e.1, hidden_tail_map (fun {_ _} h => h.1) tail⟩, e.2.1,
      hidden_tail_target_guarded e.2.2 tail⟩
  · rintro ⟨⟨hx, hy, u, e, tail⟩, hxGuard, hyGuard⟩
    exact ⟨hx, hy, u, ⟨e, hxGuard, hidden_tail_start hiddenTo hyGuard tail⟩,
      guard_hidden_tail hiddenFrom hiddenTo hyGuard tail⟩

theorem guarded_ancestral_projection_iff {edge : Rel V} {observed fromOK toOK : V → Prop}
    (hiddenFrom : ∀ v, ¬ observed v → fromOK v) (hiddenTo : ∀ v, ¬ observed v → toOK v)
    {x y : V} (seenX : observed x) (seenY : observed y) :
    Ancestor (guarded (ProjDirected edge observed) fromOK toOK) x y ↔
      Ancestor (guarded edge fromOK toOK) x y := by
  constructor
  · intro p
    exact projected_ancestral_full (ancestor_map (fun {_ _} e => (guarded_projection_iff hiddenFrom hiddenTo).mpr e) p)
  · intro p
    exact ancestor_map (fun {_ _} e => (guarded_projection_iff hiddenFrom hiddenTo).mp e)
      (observed_ancestral_projection seenX seenY p)

theorem untreated_ancestral_projection_iff {edge : Rel V} {observed sources : V → Prop}
    (seenSources : ∀ v, sources v → observed v) {x y : V} (seenX : observed x) (seenY : observed y) :
    JointGraph.UntreatedPath (ProjDirected edge observed) sources x y ↔
      JointGraph.UntreatedPath edge sources x y :=
  guarded_ancestral_projection_iff (fun v hidden ha => hidden (seenSources v ha))
    (fun v hidden ha => hidden (seenSources v ha)) seenX seenY

private theorem untreated_target {edge : Rel V} {sources : V → Prop} {x y : V}
    (first : ¬ sources x) (path : JointGraph.UntreatedPath edge sources x y) : ¬ sources y := by
  cases path with
  | refl => exact first
  | tail _ e => exact e.2.2

private theorem first_arrow_no_treated_head {edge : Rel V} {sources : V → Prop} {a w : V}
    (path : Ancestor (guarded edge (fun _ => True) (fun v => ¬ sources v)) a w) :
    w = a ∨ ∃ u, edge a u ∧ ¬ sources u ∧ JointGraph.UntreatedPath edge sources u w := by
  induction path with
  | refl => exact .inl rfl
  | @tail x y _ next ih =>
    rcases ih with equal | ⟨u, first, untreated, rest⟩
    · subst x
      exact .inr ⟨y, next.1, next.2.2, .refl _⟩
    · exact .inr ⟨u, first, untreated, .tail rest ⟨next.1, untreated_target untreated rest, next.2.2⟩⟩

private theorem causal_iff_guarded_prefix {edge : Rel V} {sources : V → Prop} {target w : V} :
    JointGraph.CausalNode edge sources target w ↔ ¬ sources w ∧
      (∃ a, sources a ∧ Ancestor (guarded edge (fun _ => True) (fun v => ¬ sources v)) a w) ∧
      JointGraph.UntreatedPath edge sources w target := by
  constructor
  · rintro ⟨wUntreated, a, u, ha, first, uUntreated, prefixPath, suffix⟩
    exact ⟨wUntreated, ⟨a, ha, ancestor_trans (.tail (.refl a) ⟨first, trivial, uUntreated⟩)
      (ancestor_map (fun {_ _} e => ⟨e.1, trivial, e.2.2⟩) prefixPath)⟩, suffix⟩
  · rintro ⟨wUntreated, ⟨a, ha, prefixPath⟩, suffix⟩
    rcases first_arrow_no_treated_head prefixPath with equal | ⟨u, first, uUntreated, route⟩
    · exact (wUntreated (equal.symm ▸ ha)).elim
    · exact ⟨wUntreated, a, u, ha, first, uUntreated, route, suffix⟩

/-- Proper causal vertices are preserved on the observed vertex set. The
prefix stops at any later treatment rather than traversing that treatment. -/
theorem observed_causal_node_iff {edge : Rel V} {observed sources : V → Prop} {target w : V}
    (seenSources : ∀ v, sources v → observed v) (seenY : observed target) (seenW : observed w) :
    JointGraph.CausalNode (ProjDirected edge observed) sources target w ↔
      JointGraph.CausalNode edge sources target w := by
  rw [causal_iff_guarded_prefix, causal_iff_guarded_prefix]
  have prefixEquiv (a : V) (ha : sources a) :
      Ancestor (guarded (ProjDirected edge observed) (fun _ => True) (fun v => ¬ sources v)) a w ↔
      Ancestor (guarded edge (fun _ => True) (fun v => ¬ sources v)) a w :=
    guarded_ancestral_projection_iff (fun _ _ => trivial) (fun v hidden hv => hidden (seenSources v hv))
      (seenSources a ha) seenW
  constructor
  · rintro ⟨nw, ⟨a, ha, p⟩, tail⟩
    exact ⟨nw, ⟨a, ha, (prefixEquiv a ha).mp p⟩,
      (untreated_ancestral_projection_iff seenSources seenW seenY).mp tail⟩
  · rintro ⟨nw, ⟨a, ha, p⟩, tail⟩
    exact ⟨nw, ⟨a, ha, (prefixEquiv a ha).mpr p⟩,
      (untreated_ancestral_projection_iff seenSources seenW seenY).mpr tail⟩


theorem hidden_tail_ancestor {edge : Rel V} {observed : V → Prop} {x y : V}
    (path : HiddenTail edge observed x y) : Ancestor edge x y := by
  induction path with
  | here => exact .refl _
  | prepend _ e _ ih => exact ancestor_trans (.tail (.refl _) e) ih

theorem hidden_tail_untreated {edge : Rel V} {observed sources : V → Prop} {x y : V}
    (seenSources : ∀ v, sources v → observed v) (yUntreated : ¬ sources y)
    (path : HiddenTail edge observed x y) : JointGraph.UntreatedPath edge sources x y :=
  hidden_tail_ancestor (guard_hidden_tail (fun v hidden hv => hidden (seenSources v hv))
    (fun v hidden hv => hidden (seenSources v hv)) yUntreated path)

theorem hidden_start_untreated {edge : Rel V} {observed sources : V → Prop} {x y : V}
    (seenSources : ∀ v, sources v → observed v) (yUntreated : ¬ sources y)
    (path : HiddenTail edge observed x y) : ¬ sources x :=
  hidden_tail_start (guard := fun v => ¬ sources v)
    (fun v hidden hv => hidden (seenSources v hv)) yUntreated path

private theorem untreated_of_no_treated_descendant {edge : Rel V} {sources : V → Prop} {x y : V}
    (allUntreated : ∀ w, Ancestor edge x w → ¬ sources w)
    (path : Ancestor edge x y) : JointGraph.UntreatedPath edge sources x y := by
  induction path with
  | refl => exact .refl _
  | tail before e ih => exact .tail ih ⟨e, allUntreated _ before, allUntreated _ (.tail before e)⟩

theorem causal_of_descendant_ancestor {edge : Rel V} {sources : V → Prop} {target w v : V}
    (wCausal : JointGraph.CausalNode edge sources target w)
    (noTreatedDescendant : ∀ x, Ancestor edge w x → ¬ sources x)
    (fromW : Ancestor edge w v) (toY : Ancestor edge v target) : JointGraph.CausalNode edge sources target v := by
  obtain ⟨_, a, h, ha, arrow, hUntreated, first, _⟩ := wCausal
  have between := untreated_of_no_treated_descendant noTreatedDescendant fromW
  have last := untreated_of_no_treated_descendant
    (fun x route => noTreatedDescendant x (ancestor_trans fromW route)) toY
  exact ⟨noTreatedDescendant v fromW, a, h, ha, arrow, hUntreated, ancestor_trans first between, last⟩

end NPAdjustment.JointProjectionRoutes

#print axioms NPAdjustment.JointProjectionRoutes.guarded_ancestral_projection_iff
#print axioms NPAdjustment.JointProjectionRoutes.observed_causal_node_iff
