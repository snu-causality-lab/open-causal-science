import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIIPaths
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.MoralTerminalBridge

/-!
# The nonancestral obstruction in Condition II

Formalizes the hardest direction in the revised paper's "Reduction of
Condition II": a treatment-connected retained vertex with a Runge
outcome attachment cannot be a highest-ranked nonancestor of treatment
and outcome in a valid core.

The augmented separation characterization and the earlier reduction to
the valid core are explicit premises. The sink, the retained-path
predecessor, the orientation of both incident edges, and the in-graph
collider splice are proved below.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

def Ancestral (g : Diagram V) (a y x : V) : Prop :=
  Ancestor g.directed x a ∨ Ancestor g.directed x y

/-- The outcome and observed intermediates on directed causal paths. -/
def CausalRoot (g : Diagram V) (a y x : V) : Prop :=
  x ≠ a ∧ Ancestor g.directed a x ∧ Ancestor g.directed x y

def AncestorClosure (g : Diagram V) (s t : V) (z : V → Prop) (v : V) : Prop :=
  ∃ u, (u = s ∨ u = t ∨ z u) ∧ Ancestor g.directed v u

def augment (g : Diagram V) (within : V → Prop) (x z : V) : Prop :=
  within x ∧ within z ∧ ∃ i o interior, ColliderPath g within x i z o interior

def avoiding (edge : Rel V) (blocked : V → Prop) (x z : V) : Prop :=
  ¬ blocked x ∧ ¬ blocked z ∧ edge x z

def AugmentedCharacterization (g : Diagram V) : Prop :=
  ∀ (s t : V) (z : V → Prop), s ≠ t → ¬ z s → ¬ z t →
    (MConnected g z s t ↔ Reach (avoiding (augment g (AncestorClosure g s t z)) z) s t)

def CutOne (set : V → Prop) (q v : V) : Prop := set v ∧ v ≠ q

def Ranking (g : Diagram V) (rank : V → Nat) : Prop :=
  ∀ ⦃x z⦄, g.directed x z → rank x < rank z

theorem ancestor_rank_le {rank : V → Nat} (ranks : Ranking g rank) {s t : V}
    (path : Ancestor g.directed s t) : rank s ≤ rank t := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ edge ih => exact Nat.le_trans ih (Nat.le_of_lt (ranks edge))

theorem proper_ancestor_rank_lt {rank : V → Nat} (ranks : Ranking g rank) {s t : V}
    (path : Ancestor g.directed s t) (different : s ≠ t) : rank s < rank t := by
  cases path with
  | refl => exact (different rfl).elim
  | tail before edge => exact Nat.lt_of_le_of_lt (ancestor_rank_le ranks before) (ranks edge)

theorem exists_highest_rank {rank : V → Nat} {s : V → Prop} {bound : Nat}
    (bounded : ∀ x, s x → rank x ≤ bound) (nonempty : ∃ x, s x) :
    ∃ x, s x ∧ ∀ z, s z → rank z ≤ rank x := by
  induction bound with
  | zero =>
      obtain ⟨x, hx⟩ := nonempty
      exact ⟨x, hx, fun z hz => Nat.le_trans (bounded z hz) (Nat.zero_le _)⟩
  | succ b ih =>
      by_cases top : ∃ x, s x ∧ rank x = b + 1
      · obtain ⟨x, hx, atTop⟩ := top
        refine ⟨x, hx, ?_⟩
        intro z hz
        rw [atTop]
        exact bounded z hz
      · apply ih
        intro z hz
        exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (bounded z hz) (fun h => top ⟨z, hz, h⟩))

/-- Disallowing more interior vertices never creates an augmented edge. -/
theorem collider_weaken {old new : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderPath g old s i t o inside)
    (weaken : ∀ x, old x → new x) : ColliderPath g new s i t o inside := by
  induction path with
  | single ne edge => exact .single ne edge
  | prepend first last fresh edge ok _ ih =>
      exact .prepend first last fresh edge (weaken _ ok) ih

theorem ColliderPath.walk {ok : V → Prop} {s t : V} {i o : Bool} {inside : List V}
    (path : ColliderPath g ok s i t o inside) : ColliderWalk g ok s i t o inside := by
  induction path with
  | single _ edge => exact .single edge
  | prepend _ _ _ edge vertex _ ih => exact .prepend edge vertex ih

theorem augment_mono {within wider : V → Prop} (included : Subset within wider)
    {s t : V} (adj : augment g within s t) : augment g wider s t := by
  obtain ⟨hs, ht, i, o, inside, path⟩ := adj
  exact ⟨included hs, included ht, i, o, inside, collider_weaken path (fun _ h => included h)⟩

theorem different_of_collider {ok : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderPath g ok s i t o inside) : s ≠ t := by
  cases path with
  | single ne _ => exact ne
  | prepend _ ne _ _ _ _ => exact ne

theorem augment_symm {within : V → Prop} {s t : V}
    (adj : augment g within s t) : augment g within t s := by
  obtain ⟨hs, ht, i, o, inside, path⟩ := adj
  obtain ⟨i', o', inside', simple, _, _⟩ :=
    simplify_collider_walk (ColliderPath.walk path).reverse (different_of_collider path).symm
  exact ⟨ht, hs, i', o', inside', simple⟩

theorem reach_first_hit {edge : Rel V} (symmetric : ∀ ⦃s t⦄, edge s t → edge t s)
    {core : V → Prop} {start q x : V} (startOutside : ¬ core start)
    (path : Reach (avoiding edge (CutOne core q)) start x) :
    (¬ core x ∧ Reach (avoiding edge core) start x) ∨
      ∃ z, ¬ core z ∧ Reach (avoiding edge core) start z ∧ edge z q := by
  induction path with
  | refl =>
      exact .inl ⟨startOutside, .refl⟩
  | @step before after _ direction ih =>
      rcases ih with ⟨outside, earlier⟩ | hit
      · have go : avoiding edge (CutOne core q) before after := by
          rcases direction with fwd | rev
          · exact fwd
          · exact ⟨rev.2.1, rev.1, symmetric rev.2.2⟩
        by_cases reachesQ : after = q
        · subst after
          exact .inr ⟨before, outside, earlier, go.2.2⟩
        · have afterOutside : ¬ core after := fun h => go.2.1 ⟨h, reachesQ⟩
          exact .inl ⟨afterOutside, .step earlier (.inl ⟨outside, afterOutside, go.2.2⟩)⟩
      · exact .inr hit

/-- The first edge is directed forward or bidirected, all later edges
are bidirected, and a direct attachment must be bidirected. -/
def Attached (g : Diagram V) (roots ancColl : V → Prop) (x : V) : Prop :=
  ∃ w, roots w ∧ ∃ i inside,
    ColliderPath g ancColl x i w true inside ∧ (inside = [] → i = true)

theorem head_at_attachment_start {ancColl : V → Prop}
    (interiorAncestral : ∀ q, ancColl q → Ancestral g a y q)
    {q w : V} {i : Bool} {inside : List V}
    (path : ColliderPath g ancColl q i w true inside)
    (directTwoHeads : inside = [] → i = true)
    (notAncestor : ¬ Ancestral g a y q) : i = true := by
  cases path with
  | single _ _ => exact directTwoHeads rfl
  | prepend _ _ _ edge middle _ =>
      cases i with
      | true => rfl
      | false =>
          have first := Ancestor.tail (.refl _) (marked_forward_of_tail edge).2
          exact (notAncestor ((interiorAncestral _ middle).imp
            (ancestor_trans first) (ancestor_trans first))).elim

theorem collider_walk_to_backdoor {roots ok : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderWalk g ok s i t o inside)
    (start : s ≠ a) (finish : t ≠ a) (member : ∀ v, ok v → v ≠ a) :
    ColliderWalk (backdoor g a roots) ok s i t o inside := by
  induction path with
  | single edge =>
      exact .single (marked_to_backdoor edge (fun _ => .inl start) (fun _ => .inl finish))
  | prepend edge here _ ih =>
      exact .prepend (marked_to_backdoor edge (fun _ => .inl start) (fun _ => .inl (member _ here)))
        here (ih (member _ here) finish)

theorem collider_walk_weaken {old new : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderWalk g old s i t o inside)
    (weaken : ∀ v, old v → new v) : ColliderWalk g new s i t o inside := by
  induction path with
  | single edge => exact .single edge
  | prepend edge here _ ih => exact .prepend edge (weaken _ here) ih

/-- At a sink of the induced graph the last mark of any path in it is a head. -/
theorem collider_arrives_head {within : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderPath g within s i t o inside)
    (start : within s) (sink : ∀ v, within v → ¬ g.directed t v) : o = true := by
  induction path with
  | single _ edge =>
      rcases edge with forward | backward | spouse
      · exact forward.2.1
      · exact (sink _ start backward.2.2).elim
      · exact spouse.2.1
  | prepend _ _ _ _ next _ ih => exact ih next sink

theorem ancestral_in_backdoor_closure {roots core : V → Prop} {v : V}
    (h : Ancestral g a y v) :
    AncestorClosure (backdoor g a roots) a y core v := by
  rcases h with reachesA | reachesY
  · rcases (ancestor_or_to_treatment reachesA :
        Ancestor (backdoor g a roots).directed v a ∨
        Ancestor (backdoor g a roots).directed v a) with h | h
    all_goals exact ⟨a, .inl rfl, h⟩
  · rcases (ancestor_or_to_treatment reachesY :
        Ancestor (backdoor g a roots).directed v y ∨
        Ancestor (backdoor g a roots).directed v a) with h | h
    · exact ⟨y, .inr (.inl rfl), h⟩
    · exact ⟨a, .inl rfl, h⟩

theorem causal_root_reaches_y {rank : V → Nat} (ranks : Ranking g rank)
    {w : V} (root : CausalRoot g a y w) :
    Ancestor (backdoor g a (CausalRoot g a y)).directed w y := by
  rcases (ancestor_or_to_treatment root.2.2 :
      Ancestor (backdoor g a (CausalRoot g a y)).directed w y ∨
      Ancestor (backdoor g a (CausalRoot g a y)).directed w a) with h | h
  · exact h
  · have before := proper_ancestor_rank_lt ranks root.2.1 root.1.symm
    have contradiction := ancestor_rank_le ranks (backdoor_ancestor_to_original h)
    omega

theorem directed_route_yield_reach {within core : V → Prop} {s t : V}
    (route : Ancestor g.directed s t)
    (permitted : ∀ x, Ancestor g.directed s x → Ancestor g.directed x t →
      within x ∧ ¬ core x) :
    Reach (avoiding (augment g within) core) s t := by
  induction route with
  | refl => exact .refl
  | @tail m t' earlier edge ih =>
      let toEnd : Ancestor g.directed m t' := .tail (.refl m) edge
      obtain ⟨hm, notCoreM⟩ := permitted m earlier toEnd
      obtain ⟨ht, notCoreT⟩ := permitted t' (.tail earlier edge) (.refl t')
      have initial := ih (fun x h1 h2 => permitted x h1 (ancestor_trans h2 toEnd))
      by_cases same : m = t'
      · simpa only [← same] using initial
      · exact .step initial (.inl ⟨notCoreM, notCoreT, hm, ht, false, true, [],
          .single same (.inl ⟨rfl, rfl, edge⟩)⟩)

def Union (left right : V → Prop) (v : V) : Prop := left v ∨ right v

/-- No directed edge from the selected top nonancestor can remain within
the ancestral graph used for the retained treatment connection. -/
theorem top_nonancestor_is_sink {rank : V → Nat} (ranks : Ranking g rank)
    {parents essential : V → Prop} (parentAnc : ∀ x, parents x → Ancestral g a y x)
    {q : V} (nonancestor : ¬ Ancestral g a y q)
    (highest : ∀ x, essential x ∧ ¬ Ancestral g a y x → rank x ≤ rank q)
    {v : V} (within : AncestorClosure (backdoor g a (CausalRoot g a y)) a y
      (Union parents essential) v)
    (edge : (backdoor g a (CausalRoot g a y)).directed q v) : False := by
  obtain ⟨s, seed, toSeed⟩ := within
  have rest := backdoor_ancestor_to_original toSeed
  have first : Ancestor g.directed q v := .tail (.refl q) edge.1
  have qToSeed := ancestor_trans first rest
  rcases seed with rfl | rfl | hp | he
  · exact nonancestor (.inl qToSeed)
  · exact nonancestor (.inr qToSeed)
  · exact nonancestor ((parentAnc _ hp).imp (ancestor_trans qToSeed) (ancestor_trans qToSeed))
  · by_cases ancestral : Ancestral g a y s
    · exact nonancestor (ancestral.imp (ancestor_trans qToSeed) (ancestor_trans qToSeed))
    · have qLt := Nat.lt_of_lt_of_le (ranks edge.1) (ancestor_rank_le ranks rest)
      exact (Nat.not_lt_of_ge (highest s ⟨he, ancestral⟩)) qLt

/-- Every causal root can reach Y along directed edges, each inside the
induced ancestral graph and outside the eligible retained core. -/
theorem root_reaches_outcome_avoiding_core {rank : V → Nat} (ranks : Ranking g rank)
    {core : V → Prop} (coreSafe : ∀ v, core v → SafeVertex g (CausalRoot g a y) v)
    {w : V} (root : CausalRoot g a y w) :
    Reach (avoiding (augment (backdoor g a (CausalRoot g a y))
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y core)) core) w y := by
  apply directed_route_yield_reach (causal_root_reaches_y ranks root)
  intro v fromW toY
  have h1 := backdoor_ancestor_to_original fromW
  have h2 := backdoor_ancestor_to_original toY
  have va : v ≠ a := by
    intro eq
    subst v
    have earlier := proper_ancestor_rank_lt ranks root.2.1 root.1.symm
    have later := ancestor_rank_le ranks h1
    omega
  have causal : CausalRoot g a y v := ⟨va, ancestor_trans root.2.1 h1, h2⟩
  exact ⟨⟨y, .inr (.inl rfl), toY⟩, fun h => coreSafe v h v causal (.refl v)⟩

/-- Explicit proof that the original outcome-attachment condition forces
the retained vertices to be ancestral. The causal roots are defined by
directed ancestry, and paths retain their exact endpoint marks. -/
theorem original_ii_implies_ancestral {rank : V → Nat} (ranks : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound)
    (aNeY : a ≠ y)
    (augmented : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    {parents essential ancColl : V → Prop}
    (parentAnc : ∀ x, parents x → Ancestral g a y x)
    (collNA : ∀ x, ancColl x → x ≠ a)
    (collAnc : ∀ x, ancColl x → Ancestral g a y x)
    (coreNA : ∀ x, Union parents essential x → x ≠ a)
    (coreSafe : ∀ x, Union parents essential x → SafeVertex g (CausalRoot g a y) x)
    (coreValid : MSeparated (backdoor g a (CausalRoot g a y))
      (Union parents essential) a y)
    (retained : ∀ q, essential q → MConnected g (CutOne (Union parents essential) q) a q)
    (attachments : ∀ q, essential q → Attached g (CausalRoot g a y) ancColl q) :
    ∀ q, essential q → Ancestral g a y q := by
  classical
  intro other essentialOther
  apply Classical.byContradiction
  intro notAnc
  obtain ⟨q, ⟨qEss, qNonAnc⟩, highest⟩ :=
    exists_highest_rank (s := fun v => essential v ∧ ¬ Ancestral g a y v)
      (fun v _ => bounded v) ⟨other, essentialOther, notAnc⟩
  let h := backdoor g a (CausalRoot g a y)
  let core := Union parents essential
  let within := AncestorClosure h a y core
  have qCore : core q := .inr qEss
  have treatmentOutside : ¬ core a := fun ha => coreNA a ha rfl
  have outcomeOutside : ¬ core y := by
    intro hy
    -- It suffices to know that Y is a causal root. The original attachment
    -- to any causal root implies the directed A-to-Y route.
    obtain ⟨w, root, _⟩ := attachments q qEss
    have rootY : CausalRoot g a y y :=
      ⟨aNeY.symm, ancestor_trans root.2.1 root.2.2, .refl y⟩
    exact coreSafe y hy y rootY (.refl y)
  have connected : MConnected h (CutOne core q) a q :=
    (treatment_mconnected_iff_backdoor
      (fun v allowed => coreSafe v allowed.1) (coreSafe q qCore)).mp (retained q qEss)
  have small := (augmented a q (CutOne core q) (coreNA q qCore).symm
    (fun t => treatmentOutside t.1) (fun conditioned => conditioned.2 rfl)).mp connected
  have large : Reach (avoiding (augment h within) (CutOne core q)) a q := by
    apply Reach.inclusion _ small
    intro s t hst
    refine ⟨hst.1, hst.2.1, augment_mono ?_ hst.2.2⟩
    intro x hx
    obtain ⟨z, hseed, path⟩ := hx
    rcases hseed with hs | hq | cond
    · exact ⟨z, .inl hs, path⟩
    · exact ⟨z, .inr (.inr (hq.symm ▸ qCore)), path⟩
    · exact ⟨z, .inr (.inr cond.1), path⟩
  have hit := reach_first_hit (edge := augment h within)
    (by intro s t edge; exact augment_symm edge) treatmentOutside large
  obtain ⟨x, xNotCore, fromA, xNext⟩ := hit.resolve_left (fun outside => outside.1 qCore)
  obtain ⟨xIn, qIn, i, o, inner, incoming⟩ := xNext
  have sink : ∀ v, within v → ¬ h.directed q v := by
    intro v hv edge
    exact top_nonancestor_is_sink ranks parentAnc qNonAnc highest hv edge
  have finalHead : o = true := collider_arrives_head incoming xIn sink
  obtain ⟨w, wRoot, first, otherInner, outgoing, direct⟩ := attachments q qEss
  have firstHead := head_at_attachment_start collAnc outgoing direct qNonAnc
  have outgoing' := collider_walk_to_backdoor (a := a) (roots := CausalRoot g a y)
    (ColliderPath.walk outgoing) (coreNA q qCore) wRoot.1 collNA
  have outgoingWithin : ColliderWalk h within q true w true otherInner := by
    rw [firstHead] at outgoing'
    exact collider_walk_weaken outgoing' (fun v hv => ancestral_in_backdoor_closure (collAnc v hv))
  have wIn : within w := ancestral_in_backdoor_closure (.inr wRoot.2.2)
  have wNotCore : ¬ core w := fun hw => coreSafe w hw w wRoot (.refl w)
  have reachesW : Reach (avoiding (augment h within) core) a w := by
    by_cases same : x = w
    · exact same ▸ fromA
    · have joined := (ColliderPath.walk incoming).join finalHead qIn outgoingWithin
      obtain ⟨s, t, internal, collider, _, _⟩ := simplify_collider_walk joined same
      exact .step fromA (.inl ⟨xNotCore, wNotCore, xIn, wIn, s, t, internal, collider⟩)
  have reachesY := reachesW.append (root_reaches_outcome_avoiding_core ranks coreSafe wRoot)
  exact coreValid ((augmented a y core aNeY treatmentOutside outcomeOutside).mpr reachesY)

#print axioms original_ii_implies_ancestral
#print axioms head_at_attachment_start

end NPAdjustment.ConditionII
