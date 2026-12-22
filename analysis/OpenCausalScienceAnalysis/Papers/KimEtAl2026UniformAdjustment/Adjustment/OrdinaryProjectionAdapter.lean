import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OrdinaryForkWitness
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.OrdinaryProjectionSeparation

/-!
Ordinary latent projection preserves m-connection for the same directed and
bidirected edge definitions used in the NP adjustment manuscript. The reused
projection theorem is phrased over an observed subtype and a promoted DAG.
-/

namespace NPAdjustment.OrdinaryProjectionAdapter

open CtfLean.BowDownward CtfLean.MSeparation CtfLean.MActiveWalks
open CtfLean.WorldTerms CtfLean.HiddenElimination CtfLean.ObservedProjection
open CtfLean.HiddenColliderDetours CtfLean.LatentSegmentCompression
open CtfLean.OrdinaryProjectionSeparation
open NPAdjustment.RestrictedBackdoorProjection NPAdjustment.OrdinaryForkWitness

variable {U V : Type}

private theorem map_ancestry {f : U → V} {g : Diagram U} {h : Diagram V}
    (direct : ∀ {x z}, g.directed x z → h.directed (f x) (f z)) {s t : U}
    (path : Ancestor g.directed s t) : Ancestor h.directed (f s) (f t) := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih (direct edge)

theorem map_connection {f : U → V} {g : Diagram U} {h : Diagram V}
    {adj : U → Prop} {adj' : V → Prop} {s t : U}
    (direct : ∀ {x z}, g.directed x z → h.directed (f x) (f z))
    (bidir : ∀ {x z}, g.bidirected x z → h.bidirected (f x) (f z))
    (given : ∀ x, adj x ↔ adj' (f x)) (distinct : f s ≠ f t)
    (connection : MConnected g adj s t) : MConnected h adj' (f s) (f t) := by
  have mark : ∀ {x z i o}, markedEdge g x i z o → markedEdge h (f x) i (f z) o := by
    intro x z i o edge
    rcases edge with ⟨hi, ho, edge⟩ | ⟨hi, ho, edge⟩ | ⟨hi, ho, edge⟩
    · exact .inl ⟨hi, ho, direct edge⟩
    · exact .inr (.inl ⟨hi, ho, direct edge⟩)
    · exact .inr (.inr ⟨hi, ho, edge.elim (fun p => .inl (bidir p)) (fun p => .inr (bidir p))⟩)
  have turn : ∀ {x i o}, ActiveAt g adj x i o → ActiveAt h adj' (f x) i o := by
    intro x i o atVertex
    refine ⟨?_, fun heads isGiven => atVertex.2 heads ((given x).mpr isGiven)⟩
    intro heads
    obtain ⟨c, hc, path⟩ := atVertex.1 heads
    exact ⟨f c, (given c).mp hc, map_ancestry direct path⟩
  have walk : ∀ {x z i o inside}, MixedWalk g (ActiveAt g adj) x i z o inside →
      MixedWalk h (ActiveAt h adj') (f x) i (f z) o (inside.map f) := by
    intro x z i o inside w
    induction w with
    | edge e => exact .edge (mark e)
    | prepend e hx _ ih => exact .prepend (mark e) (turn hx) ih
  obtain ⟨i, o, inside, w, _⟩ := connection
  exact (active_walk_iff_mconnected h adj' (f s) (f t) distinct).mp ⟨i, o, _, walk w⟩

def dag (e : Rel V) : Diagram V := ⟨e, fun _ _ => False⟩

def projection (e : Rel V) (obs : V → Prop) : Diagram V :=
  ⟨ProjDirected e obs, ProjBidirected e obs⟩

private def fullGraph (e : Rel V) (rank : V → Nat)
    (ranked : ∀ {x z}, e x z → rank x < rank z) : Graph V :=
  ⟨e, rank, ranked⟩

private def noRoots (g : Graph V) :
    RootSCM (fun _ : V => Unit) (fun _ : Empty => Unit) g :=
  ⟨fun _ _ => False, fun _ _ _ => ()⟩

private def dropRoot : Sum V Empty → V
  | .inl v => v
  | .inr r => r.elim

private theorem drop_edge (g : Graph V) {x z : Sum V Empty}
    (h : (promotedGraph (noRoots g)).parent x z) :
    g.parent (dropRoot x) (dropRoot z) := by
  cases x with
  | inl x =>
      cases z with
      | inl z => exact h
      | inr z => exact z.elim
  | inr x => exact x.elim

private theorem drop_visible (obs : V → Prop) (x : Sum V Empty) :
    promotedVisible obs x ↔ obs (dropRoot x) := by
  cases x with
  | inl x => rfl
  | inr x => exact x.elim

private theorem full_route {g : Graph V} {obs : V → Prop} {x z : V}
    (h : HiddenTail g.parent obs x z) : HiddenRoute g obs x z := by
  induction h with
  | here => exact .here _
  | prepend invisible next _ ih => exact .prepend next invisible ih

private theorem hidden_tail {g : Graph V} {obs : V → Prop} {x z : V}
    (h : HiddenRoute g obs x z) : HiddenTail g.parent obs x z := by
  induction h with
  | here => exact .here _
  | prepend next invisible _ ih => exact .prepend invisible next ih

private theorem drop_route {g : Graph V} {obs : V → Prop} {x z : Sum V Empty}
    (h : HiddenRoute (promotedGraph (noRoots g)) (promotedVisible obs) x z) :
    HiddenTail g.parent obs (dropRoot x) (dropRoot z) := by
  induction h with
  | here => exact .here _
  | prepend next invisible _ ih =>
      exact .prepend (fun hv => invisible ((drop_visible obs _).mpr hv)) (drop_edge g next) ih

private theorem promote_arm {g : Graph V} {obs : V → Prop} {x z : V} {arm : List V}
    (h : Arm g.parent obs x z arm) :
    HiddenArm (promotedGraph (noRoots g)) (promotedVisible obs)
      (.inl x) (.inl z) (arm.map Sum.inl) := by
  induction h with
  | here => exact .here _
  | @next x p z rest invisible step _ ih =>
      exact HiddenArm.prepend (graph := promotedGraph (noRoots g))
        (visible := promotedVisible obs) (x := Sum.inl p) step invisible ih

private theorem directed_iff {g : Graph V} {obs : V → Prop} (x z : Observed obs) :
    (ordinaryProjection (noRoots g) obs).directed x z ↔ ProjDirected g.parent obs x.val z.val := by
  constructor
  · rintro ⟨u, tail, e⟩
    exact ⟨x.property, z.property, u, e, hidden_tail tail⟩
  · rintro ⟨_, _, u, e, tail⟩
    exact ⟨u, full_route tail, e⟩

private theorem bidirected_iff {g : Graph V} {obs : V → Prop} (x z : Observed obs) :
    (ordinaryProjection (noRoots g) obs).bidirected x z ↔
      ProjBidirected g.parent obs x.val z.val := by
  constructor
  · rintro ⟨distinct, apex, left, right, hidden, lp, rp, _⟩
    exact ⟨x.property, z.property, fun h => distinct (Subtype.ext h),
      dropRoot apex, fun h => hidden ((drop_visible obs apex).mpr h),
      drop_route lp.route, drop_route rp.route⟩
  · intro edge
    obtain ⟨_, _, distinct, apex, left, right, hidden, lp, rp, _, _, disjoint⟩ :=
      (projected_bidirected_iff_simple_fork g.rank g.parentBefore x.val z.val).mp edge
    refine ⟨fun eq => distinct (congrArg Subtype.val eq), .inl apex, left.map Sum.inl,
      right.map Sum.inl, hidden, promote_arm lp, promote_arm rp, ?_⟩
    intro node hl hr
    obtain ⟨l, memL, eqL⟩ := List.mem_map.mp hl
    obtain ⟨r, memR, eqR⟩ := List.mem_map.mp hr
    exact disjoint l memL (Sum.inl.inj (eqR.trans eqL.symm) ▸ memR)

private noncomputable def onObserved {obs : V → Prop} (fallback : Observed obs) (v : V) :
    Observed obs := by
  classical
  exact if h : obs v then ⟨v, h⟩ else fallback

private theorem select_observed {obs : V → Prop} (fallback x : Observed obs) :
    onObserved fallback x.val = x := by
  classical
  simp [onObserved, x.property]

private theorem observed_connection {g : Graph V} {obs adj : V → Prop} (s t : Observed obs)
    (distinct : s.val ≠ t.val) (support : ∀ v, adj v → obs v) (outside : ¬ adj s.val) :
    MConnected (ordinaryProjection (noRoots g) obs) (fun v => adj v.val) s t ↔
      MConnected (projection g.parent obs) adj s.val t.val := by
  classical
  constructor
  · apply map_connection (f := Subtype.val)
      (fun h => (directed_iff _ _).mp h)
      (fun h => (bidirected_iff _ _).mp h) (fun _ => Iff.rfl) distinct
  · intro h
    have hd : onObserved s s.val ≠ onObserved s t.val := by
      rw [select_observed s s, select_observed s t]
      exact fun same => distinct (congrArg Subtype.val same)
    have edgeD : ∀ {x z}, (projection g.parent obs).directed x z →
        (ordinaryProjection (noRoots g) obs).directed (onObserved s x) (onObserved s z) := by
      intro x z edge
      have hx : obs x := edge.1
      have hz : obs z := edge.2.1
      apply (directed_iff _ _).mpr
      simpa only [projection, onObserved, dite_eq_left hx, dite_eq_left hz] using edge
    have edgeB : ∀ {x z}, (projection g.parent obs).bidirected x z →
        (ordinaryProjection (noRoots g) obs).bidirected (onObserved s x) (onObserved s z) := by
      intro x z edge
      have hx : obs x := edge.1
      have hz : obs z := edge.2.1
      apply (bidirected_iff _ _).mpr
      simpa only [projection, onObserved, dite_eq_left hx, dite_eq_left hz] using edge
    have given : ∀ x, adj x ↔ adj (onObserved s x).val := by
      intro x
      by_cases hx : obs x
      · simp [onObserved, hx]
      · simpa only [onObserved, dite_eq_right hx] using
          (iff_of_false (fun h => hx (support _ h)) outside)
    have mapped := map_connection (f := onObserved s) (adj' := fun v => adj v.val) edgeD edgeB given hd h
    rwa [select_observed s s, select_observed s t] at mapped

private theorem promoted_connection {g : Graph V} {obs adj : V → Prop} {s t : V}
    (distinct : s ≠ t) (support : ∀ v, adj v → obs v) :
    MConnected (dagDiagram (promotedGraph (noRoots g)))
      (promotedCondition obs (fun v => adj v.val)) (.inl s) (.inl t) ↔
      MConnected (dag g.parent) adj s t := by
  constructor
  · exact map_connection (f := dropRoot) (drop_edge g)
      (fun h => False.elim h)
      (fun x => by
        cases x with
        | inl x => exact ⟨fun h => h.choose_spec, fun h => ⟨support _ h, h⟩⟩
        | inr x => exact x.elim) distinct
  · exact map_connection (f := Sum.inl) (fun h => h) (fun h => False.elim h)
      (fun x => ⟨fun h => ⟨support _ h, h⟩, fun h => h.choose_spec⟩)
      (fun h => distinct (Sum.inl.inj h))

/-- The proved CTF ordinary projection theorem specialized to an ordinary
ranked DAG with its observed graph represented on the full vertex type. -/
theorem ordinary_projection_connection_iff {e : Rel V} {obs adj : V → Prop} {s t : V}
    (rank : V → Nat) (ranked : ∀ {x z}, e x z → rank x < rank z)
    (hs : obs s) (ht : obs t) (distinct : s ≠ t) (support : ∀ v, adj v → obs v)
    (outside : ¬ adj s) :
    MConnected (projection e obs) adj s t ↔ MConnected (dag e) adj s t := by
  let g := fullGraph e rank ranked
  let so : Observed obs := ⟨s, hs⟩
  let to : Observed obs := ⟨t, ht⟩
  exact (observed_connection (g := g) so to distinct support outside).symm.trans
    ((ordinary_mconnection_iff (noRoots g) (fun v => adj v.val) so to).trans
      (promoted_connection (g := g) distinct support))

#print axioms ordinary_projection_connection_iff

end NPAdjustment.OrdinaryProjectionAdapter
