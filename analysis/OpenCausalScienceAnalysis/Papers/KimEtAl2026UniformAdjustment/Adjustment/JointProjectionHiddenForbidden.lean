import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProjectionValidity
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.RungeTheoremOne

namespace NPAdjustment.JointProjectionHiddenForbidden

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation CtfLean.MActiveWalks
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary
open NPAdjustment.RestrictedBackdoorProjection (HiddenTail ProjDirected ProjBidirected)
open NPAdjustment.OrdinaryProjectionAdapter (dag projection)
open NPAdjustment.ProjectionForbiddenWitness (projected_ancestral_full observed_ancestral_projection)
open NPAdjustment.JointProjectionRoutes
open NPAdjustment.ConditionII (connected_extend_descendant)

variable {V : Type}

private theorem hidden_tail_append {edge : Rel V} {observed : V → Prop} {x u y : V}
    (first : HiddenTail edge observed x u) (last : HiddenTail edge observed u y) : HiddenTail edge observed x y := by
  induction first with
  | here => exact last
  | prepend hidden step _ ih => exact .prepend hidden step (ih last)

private theorem hidden_route {edge : Rel V} {observed : V → Prop} {x y : V}
    (path : Ancestor edge x y)
    (noSeen : ∀ v, Ancestor edge x v → Ancestor edge v y → ¬ observed v) : HiddenTail edge observed x y := by
  induction path with
  | refl => exact .here _
  | @tail u v before step ih =>
    have uHidden := noSeen u before (.tail (.refl u) step)
    have beforeHidden := ih (fun q toQ toU => noSeen q toQ (.tail toU step))
    exact hidden_tail_append beforeHidden (.prepend uHidden step (.here v))

private theorem first_seen_or_end_hidden {edge : Rel V} {observed : V → Prop} {x y : V}
    (path : Ancestor edge x y) (hiddenX : ¬ observed x) :
    (HiddenTail edge observed x y ∧ ¬ observed y) ∨
      ∃ v, observed v ∧ HiddenTail edge observed x v ∧ Ancestor edge v y := by
  induction path with
  | refl => exact .inl ⟨.here _, hiddenX⟩
  | @tail u y _ step ih =>
    rcases ih with ⟨first, hidden⟩ | ⟨v, seen, first, rest⟩
    · have extended := hidden_tail_append first (.prepend hidden step (.here y))
      by_cases seenY : observed y
      · exact .inr ⟨y, seenY, extended, .refl _⟩
      · exact .inl ⟨extended, seenY⟩
    · exact .inr ⟨v, seen, first, .tail rest step⟩

private theorem first_seen {edge : Rel V} {observed : V → Prop} {x y : V}
    (path : Ancestor edge x y) (hiddenX : ¬ observed x) (seenY : observed y) :
    ∃ v, observed v ∧ HiddenTail edge observed x v ∧ Ancestor edge v y :=
  (first_seen_or_end_hidden path hiddenX).elim (fun none => (none.2 seenY).elim) id

theorem projected_forbidden_in_full {edge : Rel V} {observed sources : V → Prop} {target v : V}
    (seenSources : ∀ x, sources x → observed x) (seenTarget : observed target)
    (blocked : JointGraph.Forbidden (ProjDirected edge observed) sources target v) :
    JointGraph.Forbidden edge sources target v := by
  rcases blocked with source | ⟨w, root, reaches⟩
  · exact .inl source
  · have seenW : observed w := by
      rcases root with ⟨_, a, h, _, arrow, _, prefixPath, _⟩
      induction prefixPath with
      | refl => exact arrow.2.1
      | tail _ e _ => exact e.1.2.1
    exact .inr ⟨w, (observed_causal_node_iff seenSources seenTarget seenW).mp root,
      projected_ancestral_full reaches⟩

private theorem retained_descendant_ancestry {edge : Rel V} {observed sources : V → Prop}
    {target x y : V} (noTreated : ∀ v, Ancestor (ProjDirected edge observed) x v → ¬ sources v)
    (path : Ancestor (ProjDirected edge observed) x y) :
    Ancestor (properBackdoor (projection edge observed) sources target).directed x y := by
  induction path with
  | refl => exact .refl _
  | tail before e ih => exact .tail ih ⟨e, fun deleted => noTreated _ before deleted.1⟩

/-- A hidden proper causal vertex can make a full forbidden vertex absent
from the projected forbidden set. Including such a vertex still opens a
proper back-door walk in the projection. -/
theorem projected_valid_avoids_full_forbidden {edge : Rel V} {observed sources base selected : V → Prop}
    {target : V} (irrefl : ∀ v, ¬ edge v v) (different : ¬ sources target)
    (priorValid : valid (dag edge) sources target base) (seenSources : ∀ v, sources v → observed v)
    (seenTarget : observed target) (seenSelected : ∀ v, selected v → observed v)
    (adjusts : valid (projection edge observed) sources target selected) :
    ∀ v, selected v → allowed (dag edge) sources target v := by
  intro v selectedV blocked
  let p := projection edge observed
  let h := properBackdoor p sources target
  have seenV := seenSelected v selectedV
  have permittedV := adjusts.1 selectedV
  rcases blocked with source | ⟨w, wRoot, wv⟩
  · exact permittedV (.inl source)
  · have noObservedRoot (u : V) (uRoot : roots (dag edge) sources target u)
        (route : Ancestor edge u v) : ¬ observed u := by
      intro seenU
      have projectedRoot := (observed_causal_node_iff seenSources seenTarget seenU).mpr uRoot
      exact permittedV (.inr ⟨u, projectedRoot, observed_ancestral_projection seenU seenV route⟩)
    have wHidden := noObservedRoot w wRoot wv
    have noTreatedW (q : V) (route : Ancestor edge w q) : ¬ sources q := fun hq =>
      no_treated_descendant_of_root irrefl different priorValid wRoot hq route
    obtain ⟨_, a, u, ha, head, uUntreated, prefixPath, wToY⟩ := wRoot
    have uvUntreated := ancestor_trans prefixPath wToY
    have uRoot : roots (dag edge) sources target u :=
      ⟨uUntreated, a, u, ha, head, uUntreated, .refl _, uvUntreated⟩
    have uToW : Ancestor edge u w := JointCanonicalAdjustment.ancestor_map (fun {_ _} e => e.1) prefixPath
    have wy : Ancestor edge w target := JointCanonicalAdjustment.ancestor_map (fun {_ _} e => e.1) wToY
    have noTreatedU (q : V) (route : Ancestor edge u q) : ¬ sources q := fun hq =>
      no_treated_descendant_of_root irrefl different priorValid uRoot hq route
    have hiddenPrefix := hidden_route uToW (fun q uq qw => noObservedRoot q
      (causal_of_descendant_ancestor uRoot noTreatedU uq (ancestor_trans qw wy)) (ancestor_trans qw wv))
    obtain ⟨x, seenX, wx, xv⟩ := first_seen wv wHidden seenV
    obtain ⟨b, seenB, wb, byPath⟩ := first_seen wy wHidden seenTarget
    have bRoot : roots p sources target b := (observed_causal_node_iff seenSources seenTarget seenB).mpr
      (causal_of_descendant_ancestor (show roots (dag edge) sources target w from
        ⟨noTreatedW w (.refl _), a, u, ha, head, uUntreated, prefixPath, wToY⟩)
        noTreatedW (hidden_tail_ancestor wb) byPath)
    have projectedXV := observed_ancestral_projection seenX seenV xv
    have xNotB : x ≠ b := fun same => permittedV (.inr ⟨x, same.symm ▸ bRoot, projectedXV⟩)
    have ax : ProjDirected edge observed a x := ⟨seenSources a ha, seenX, u, head,
      hidden_tail_append hiddenPrefix wx⟩
    have keepAX : h.directed a x := by
      refine ⟨ax, ?_⟩
      intro deleted
      have xRoot : roots p sources target x := ⟨deleted.2.1, a, x, ha, ax,
        deleted.2.1, .refl _, deleted.2.2⟩
      exact permittedV (.inr ⟨x, xRoot, projectedXV⟩)
    have spouse : h.bidirected x b := ⟨seenX, seenB, xNotB, w, wHidden, wx, wb⟩
    have xToV : Ancestor h.directed x v := retained_descendant_ancestry (fun q route =>
      noTreatedW q (ancestor_trans (hidden_tail_ancestor wx) (projected_ancestral_full route))) projectedXV
    have turn : ActiveAt h selected x true true :=
      ⟨fun _ => ⟨v, selectedV, xToV⟩, fun none => (none ⟨rfl, rfl⟩).elim⟩
    have lead : ActiveWalk h selected a b :=
      ⟨false, true, [x], .prepend (.inl ⟨rfl, rfl, keepAX⟩) turn (.edge (.inr (.inr ⟨rfl, rfl, .inl spouse⟩)))⟩
    have aNotB : a ≠ b := fun same => root_outside_sources bRoot (same ▸ ha)
    have aNotY : a ≠ target := fun same => different (same ▸ ha)
    have connectsB := (active_walk_iff_mconnected h selected a b aNotB).mp lead
    apply adjusts.2 a ha
    exact connected_extend_descendant connectsB (root_reaches_target bRoot)
      (fun q route hq => adjusts.1 hq (.inr ⟨b, bRoot, JointCanonicalAdjustment.ancestor_to_original route⟩)) aNotY

/-- Observed adjustment validity is identical in the ranked full DAG and
its ordinary projection whenever the full DAG admits adjustment. -/
theorem adjustment_validity_projection_iff {edge : Rel V} {observed sources base selected : V → Prop}
    {target : V} (rank : V → Nat) (ranked : ∀ {x y}, edge x y → rank x < rank y)
    (different : ¬ sources target) (priorValid : valid (dag edge) sources target base)
    (seenSources : ∀ v, sources v → observed v) (seenTarget : observed target)
    (seenSelected : ∀ v, selected v → observed v) :
    valid (dag edge) sources target selected ↔ valid (projection edge observed) sources target selected := by
  constructor
  · intro full
    have permitted (v : V) (hv : selected v) := full.1 hv
    exact ⟨fun {_} hz blocked => full.1 hz (projected_forbidden_in_full seenSources seenTarget blocked),
      (JointProjectionValidity.proper_backdoor_separation_iff rank ranked different priorValid
        seenSources seenTarget seenSelected permitted).mp full.2⟩
  · intro proj
    have permitted := projected_valid_avoids_full_forbidden (fun v step => Nat.lt_irrefl (rank v) (ranked step))
      different priorValid seenSources seenTarget seenSelected proj
    exact ⟨fun {_} hz => permitted _ hz,
      (JointProjectionValidity.proper_backdoor_separation_iff rank ranked different priorValid
        seenSources seenTarget seenSelected permitted).mpr proj.2⟩

end NPAdjustment.JointProjectionHiddenForbidden

#print axioms NPAdjustment.JointProjectionHiddenForbidden.projected_valid_avoids_full_forbidden
#print axioms NPAdjustment.JointProjectionHiddenForbidden.adjustment_validity_projection_iff
