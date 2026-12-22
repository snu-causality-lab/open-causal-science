import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.RestrictedBackdoorProjection
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks

/-!
The forbidden set can shrink under ordinary latent projection, but validity
does not gain any set containing a lost forbidden vertex. Full DAG paths give
an active projected proper-backdoor walk A → X ↔ W → ⋯ → Y. The collider X
reaches the conditioned vertex on a retained route; every other interior node
on the directed suffix is projected-forbidden and therefore unconditioned.
-/

namespace NPAdjustment.ProjectionForbiddenWitness

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation CtfLean.MActiveWalks
open NPAdjustment.RestrictedBackdoorProjection

variable {V : Type} {e : Rel V} {obs adj : V → Prop} {a y : V}

private theorem once {b : Rel V} {x z : V} (h : b x z) : Ancestor b x z :=
  .tail (.refl x) h

private theorem rank_le {b : Rel V} {x z : V} (rank : V → Nat)
    (ranked : ∀ {p q}, b p q → rank p < rank q) (h : Ancestor b x z) :
    rank x ≤ rank z := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ edge ih => exact Nat.le_trans ih (Nat.le_of_lt (ranked edge))

private theorem rank_lt {b : Rel V} {x z : V} (rank : V → Nat)
    (ranked : ∀ {p q}, b p q → rank p < rank q) (h : Ancestor b x z)
    (hne : x ≠ z) : rank x < rank z := by
  cases h with
  | refl => exact (hne rfl).elim
  | tail earlier edge =>
      exact Nat.lt_of_le_of_lt (rank_le rank ranked earlier) (ranked edge)

private theorem append_hidden {s x z : V} (path : HiddenTail e obs s x)
    (hx : ¬ obs x) (step : e x z) : HiddenTail e obs s z := by
  induction path with
  | here => exact .prepend hx step (.here z)
  | prepend hhidden edge _ ih => exact .prepend hhidden edge (ih hx step)

private theorem join_hidden {s x z : V}
    (first : HiddenTail e obs s x) (last : HiddenTail e obs x z) :
    HiddenTail e obs s z := by
  induction first with
  | here => exact last
  | prepend hidden edge _ ih => exact .prepend hidden edge (ih last)

private theorem hidden_ancestor {s x : V} (path : HiddenTail e obs s x) : Ancestor e s x := by
  induction path with
  | here => exact .refl _
  | prepend _ edge _ ih => exact ancestor_trans (once edge) ih

private theorem projected_edge_rank (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q)
    {x z : V} (edge : ProjDirected e obs x z) : rank x < rank z := by
  obtain ⟨_, _, w, first, tail⟩ := edge
  exact Nat.lt_of_lt_of_le (ranked first) (rank_le rank ranked (hidden_ancestor tail))

/-- Compress one directed ancestral route at every observed encounter.
For a hidden endpoint, also retain the final hidden tail. -/
private theorem compress_partial {s x : V} (hs : obs s) (h : Ancestor e s x) :
    ∃ o, obs o ∧ Ancestor (ProjDirected e obs) s o ∧
      (o = x ∨ (¬ obs x ∧ ∃ u, e o u ∧ HiddenTail e obs u x)) := by
  classical
  induction h with
  | refl => exact ⟨s, hs, .refl s, Or.inl rfl⟩
  | @tail p q _ step ih =>
      obtain ⟨o, seen, reaches, stop | ⟨hidden, u, first, segment⟩⟩ := ih
      · subst p
        by_cases hq : obs q
        · exact ⟨q, hq, .tail reaches ⟨seen, hq, q, step, .here q⟩, Or.inl rfl⟩
        · exact ⟨o, seen, reaches, Or.inr ⟨hq, q, step, .here q⟩⟩
      · have extended := append_hidden segment hidden step
        by_cases hq : obs q
        · exact ⟨q, hq, .tail reaches ⟨seen, hq, u, first, extended⟩, Or.inl rfl⟩
        · exact ⟨o, seen, reaches, Or.inr ⟨hq, u, first, extended⟩⟩

theorem observed_ancestral_projection {s z : V} (hs : obs s) (hz : obs z)
    (h : Ancestor e s z) : Ancestor (ProjDirected e obs) s z := by
  obtain ⟨o, _, reaches, stop | hidden⟩ := compress_partial hs h
  · exact stop ▸ reaches
  · exact (hidden.1 hz).elim

/-- Each projected directed edge expands through its defining full path. -/
theorem projected_ancestral_full {s z : V}
    (h : Ancestor (ProjDirected e obs) s z) : Ancestor e s z := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
      obtain ⟨_, _, _, first, last⟩ := step
      exact ancestor_trans (.tail ih first) (hidden_ancestor last)

theorem observed_causal_node_iff {v : V} (ha : obs a) (hy : obs y) (hv : obs v) :
    CausalNode (ProjDirected e obs) a y v ↔ CausalNode e a y v :=
  ⟨fun c => ⟨c.1, projected_ancestral_full c.2.1, projected_ancestral_full c.2.2⟩,
    fun c => ⟨c.1, observed_ancestral_projection ha hv c.2.1,
      observed_ancestral_projection hv hy c.2.2⟩⟩

theorem projected_forbidden_in_full {z : V}
    (forbidden : Forbidden (ProjDirected e obs) a y z) : Forbidden e a y z := by
  rcases forbidden with same | ⟨v, cause, desc⟩
  · exact Or.inl same
  · exact Or.inr ⟨v, ⟨cause.1, projected_ancestral_full cause.2.1,
      projected_ancestral_full cause.2.2⟩, projected_ancestral_full desc⟩

private theorem first_observed_or_hidden {u z : V} (hu : ¬ obs u) (h : Ancestor e u z) :
    (HiddenTail e obs u z ∧ ¬ obs z) ∨
      ∃ x, obs x ∧ HiddenTail e obs u x ∧ Ancestor e x z := by
  classical
  induction h with
  | refl => exact Or.inl ⟨.here u, hu⟩
  | @tail p q _ step ih =>
      rcases ih with ⟨lead, hidden⟩ | ⟨x, seen, before, after⟩
      · have extended := append_hidden lead hidden step
        by_cases hq : obs q
        · exact Or.inr ⟨q, hq, extended, .refl q⟩
        · exact Or.inl ⟨extended, hq⟩
      · exact Or.inr ⟨x, seen, before, .tail after step⟩

private theorem first_observed {u z : V} (hu : ¬ obs u) (hz : obs z) (h : Ancestor e u z) :
    ∃ x, obs x ∧ HiddenTail e obs u x ∧ Ancestor e x z :=
  (first_observed_or_hidden hu h).elim (fun bad => (bad.2 hz).elim) id

private theorem prefix_from_treatment {u : V} (h : Ancestor e a u) (hne : u ≠ a)
    (noSeen : ∀ v, v ≠ a → Ancestor e a v → Ancestor e v u → ¬ obs v) :
    ∃ p, e a p ∧ HiddenTail e obs p u := by
  classical
  revert hne noSeen
  induction h with
  | refl =>
      intro impossible
      exact (impossible rfl).elim
  | @tail x z earlier step ih =>
      intro _ noSeen
      by_cases hxa : x = a
      · subst x
        exact ⟨z, step, .here z⟩
      · obtain ⟨p, first, rest⟩ := ih hxa
          (fun v hva hav hvx => noSeen v hva hav (.tail hvx step))
        exact ⟨p, first, append_hidden rest (noSeen x hxa earlier (once step)) step⟩

/-- Convert a full forbidden witness surviving projection into the first
observed exits from the hidden diverging routes and a projected collider. -/
theorem lost_forbidden_fork {z : V} (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q)
    (ha : obs a) (hy : obs y) (hz : obs z)
    (oldForbidden : Forbidden e a y z)
    (newEligible : ¬ Forbidden (ProjDirected e obs) a y z) :
    ∃ x w, ProjDirected e obs a x ∧ ProjBidirected e obs x w ∧
      Ancestor (ProjDirected e obs) x z ∧ ¬ Forbidden (ProjDirected e obs) a y x ∧
      CausalNode (ProjDirected e obs) a y w := by
  have forbidden_if_observed {v : V} (hv : obs v)
      (cause : CausalNode e a y v) (hzFrom : Ancestor e v z) : False := by
    exact newEligible (Or.inr ⟨v, ⟨cause.1, observed_ancestral_projection ha hv cause.2.1,
      observed_ancestral_projection hv hy cause.2.2⟩, observed_ancestral_projection hv hz hzFrom⟩)
  rcases oldForbidden with hza | ⟨u, ⟨hua, hau, huy⟩, huz⟩
  · exact (newEligible (Or.inl hza)).elim
  have hu : ¬ obs u := fun seen => forbidden_if_observed seen ⟨hua, hau, huy⟩ huz
  obtain ⟨x, hx, ux, xz⟩ := first_observed hu hz huz
  obtain ⟨w, hw, uw, wy⟩ := first_observed hu hy huy
  have noSeen : ∀ v, v ≠ a → Ancestor e a v → Ancestor e v u → ¬ obs v := by
    intro v hva hav hvu seen
    exact forbidden_if_observed seen ⟨hva, hav, ancestor_trans hvu huy⟩ (ancestor_trans hvu huz)
  obtain ⟨p, head, tail⟩ := prefix_from_treatment hau hua noSeen
  have ax : ProjDirected e obs a x := ⟨ha, hx, p, head, join_hidden tail ux⟩
  have xz' := observed_ancestral_projection hx hz xz
  have xEligible : ¬ Forbidden (ProjDirected e obs) a y x := by
    rintro (same | ⟨v, cause, vx⟩)
    · exact Nat.lt_irrefl _ (same ▸ projected_edge_rank (obs := obs) rank ranked ax)
    · exact newEligible (Or.inr ⟨v, cause, ancestor_trans vx xz'⟩)
  have hwCause : CausalNode (ProjDirected e obs) a y w := by
    have hAW := ancestor_trans hau (hidden_ancestor uw)
    have rankAW := Nat.lt_of_lt_of_le (rank_lt rank ranked hau (Ne.symm hua))
      (rank_le rank ranked (hidden_ancestor uw))
    exact ⟨fun same => Nat.lt_irrefl _ (same ▸ rankAW),
      observed_ancestral_projection ha hw hAW, observed_ancestral_projection hw hy wy⟩
  have diff : x ≠ w := by
    intro same
    subst x
    exact xEligible (Or.inr ⟨w, hwCause, .refl w⟩)
  exact ⟨x, w, ax, ⟨hx, hw, diff, u, hu, ux, uw⟩, xz', xEligible, hwCause⟩

def projectedBackdoor (e : Rel V) (obs : V → Prop) (a y : V) : Diagram V :=
  ⟨Backdoor (ProjDirected e obs) a y, ProjBidirected e obs⟩

private theorem later_route_in_backdoor {x z : V} (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q)
    (later : rank a < rank x) (path : Ancestor (ProjDirected e obs) x z) :
    Ancestor (projectedBackdoor e obs a y).directed x z := by
  induction path with
  | refl => exact .refl _
  | @tail p q earlier edge ih =>
      have laterP := Nat.lt_of_lt_of_le later
        (rank_le rank (projected_edge_rank rank ranked) earlier)
      exact .tail ih ⟨edge, fun h => Nat.lt_irrefl _ (h.1 ▸ laterP)⟩

private theorem append_directed_suffix {w endpt : V} {first : List V}
    (rank : V → Nat) (ranked : ∀ {p q}, e p q → rank p < rank q)
    (avoids : ∀ v, adj v → ¬ Forbidden (ProjDirected e obs) a y v)
    (causeW : CausalNode (ProjDirected e obs) a y w)
    (lead : MixedWalk (projectedBackdoor e obs a y) (ActiveAt (projectedBackdoor e obs a y) adj)
      a false w true first)
    (path : Ancestor (ProjDirected e obs) w endpt)
    (toY : Ancestor (ProjDirected e obs) endpt y) :
    ∃ inside, MixedWalk (projectedBackdoor e obs a y) (ActiveAt (projectedBackdoor e obs a y) adj)
      a false endpt true inside := by
  revert toY
  induction path with
  | refl =>
      intro _
      exact ⟨first, lead⟩
  | @tail p q earlier edge ih =>
      intro toY
      have earlierToY : Ancestor (ProjDirected e obs) p y := ancestor_trans (once edge) toY
      obtain ⟨inside, accumulated⟩ := ih earlierToY
      have rankAW := rank_lt rank (projected_edge_rank rank ranked) causeW.2.1 (Ne.symm causeW.1)
      have rankAP := Nat.lt_of_lt_of_le rankAW
        (rank_le rank (projected_edge_rank rank ranked) earlier)
      have hp : p ≠ a := fun same => Nat.lt_irrefl _ (same ▸ rankAP)
      have notAdjusted : ¬ adj p := fun hpAdj => avoids p hpAdj
        (Or.inr ⟨p, ⟨hp, ancestor_trans causeW.2.1 earlier, earlierToY⟩, .refl p⟩)
      have turn : ActiveAt (projectedBackdoor e obs a y) adj p true false :=
        ⟨fun heads => Bool.noConfusion heads.2, fun _ => notAdjusted⟩
      have out : markedEdge (projectedBackdoor e obs a y) p false q true :=
        Or.inl ⟨rfl, rfl, edge, fun lost => hp lost.1⟩
      exact ⟨inside ++ [p], accumulated.join turn (.edge out)⟩

/-- A projected-eligible adjustment candidate containing a full forbidden
vertex fails the projected proper-backdoor graphical separation test. -/
theorem lost_forbidden_blocks_no_valid {z : V} (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q)
    (ha : obs a) (hy : obs y) (hz : obs z) (hne : a ≠ y)
    (oldForbidden : Forbidden e a y z) (inAdjust : adj z)
    (avoids : ∀ v, adj v → ¬ Forbidden (ProjDirected e obs) a y v) :
    MConnected (projectedBackdoor e obs a y) adj a y := by
  obtain ⟨x, w, ax, xw, xz, goodX, causeW⟩ :=
    lost_forbidden_fork rank ranked ha hy hz oldForbidden (avoids z inAdjust)
  have rankAX := projected_edge_rank rank ranked ax
  have hx : x ≠ a := fun same => Nat.lt_irrefl _ (same ▸ rankAX)
  have keepAX : (projectedBackdoor e obs a y).directed a x :=
    ⟨ax, fun deleted => goodX (Or.inr ⟨x, ⟨hx, once ax, deleted.2⟩, .refl x⟩)⟩
  have start : markedEdge (projectedBackdoor e obs a y) a false x true :=
    Or.inl ⟨rfl, rfl, keepAX⟩
  have spouse : markedEdge (projectedBackdoor e obs a y) x true w true :=
    Or.inr (Or.inr ⟨rfl, rfl, Or.inl xw⟩)
  have activeX : ActiveAt (projectedBackdoor e obs a y) adj x true true :=
    ⟨fun _ => ⟨z, inAdjust, later_route_in_backdoor rank ranked rankAX xz⟩,
     fun missing => (missing ⟨rfl, rfl⟩).elim⟩
  have lead : MixedWalk (projectedBackdoor e obs a y) (ActiveAt (projectedBackdoor e obs a y) adj)
      a false w true [x] := .prepend start activeX (.edge spouse)
  obtain ⟨inside, active⟩ := append_directed_suffix (y := y) rank ranked avoids causeW lead
    causeW.2.2 (.refl y)
  exact (active_walk_iff_mconnected _ _ a y hne).mp ⟨false, true, inside, active⟩

theorem projected_valid_avoids_full_forbidden (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q)
    (ha : obs a) (hy : obs y) (hne : a ≠ y)
    (observedCandidate : ∀ v, adj v → obs v)
    (avoids : ∀ v, adj v → ¬ Forbidden (ProjDirected e obs) a y v)
    (separated : MSeparated (projectedBackdoor e obs a y) adj a y) :
    ∀ z, adj z → ¬ Forbidden e a y z := by
  intro z inc oldForbidden
  exact separated (lost_forbidden_blocks_no_valid rank ranked ha hy
    (observedCandidate z inc) hne oldForbidden inc avoids)

#print axioms observed_ancestral_projection
#print axioms observed_causal_node_iff
#print axioms projected_forbidden_in_full
#print axioms lost_forbidden_fork
#print axioms lost_forbidden_blocks_no_valid
#print axioms projected_valid_avoids_full_forbidden

end NPAdjustment.ProjectionForbiddenWitness
