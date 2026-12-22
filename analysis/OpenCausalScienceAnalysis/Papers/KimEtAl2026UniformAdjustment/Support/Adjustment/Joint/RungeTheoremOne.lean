import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.SufficiencyPaths
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.OutcomeBoundary
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.AugmentedSeparation
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.SufficiencyGraph

/-!
# Runge (2021): the blocking conjunct of Theorem 1 and Lemma B.7

Runge (2021, NeurIPS, "Necessary and sufficient graphical conditions for optimal adjustment
sets in causal graphical models with hidden variables"), Theorem 1: Runge's set `O` is a valid
adjustment set whenever some valid adjustment set exists.  Its forbidden-set conjunct is
`runge_is_eligible`; this module proves the blocking conjunct (`runge_blocks_of_valid`) and
Lemma B.7 (`runge_descendant_connected`: every descendant of an excluded boundary vertex, an
N-node, is connected to the treatment given `O`).  The public
`OpenCausalScience.Papers.Runge2021.OSetForbidden` (commit `2418741`) proves only the
forbidden-set conjunct and lists blocking as open; no public module states Lemma B.7.

Notation: `R` the causal roots (the outcome and the mediators), `L` the eligible ancestors of
`a` or `y` (Runge's `vancs`), `C` Runge's colliders, `O = P ∪ C ∪ pa(C)`.

*Blocking.*  Take an `O`-active walk from `a` to `y` in the proper back-door graph and the
first vertex `w` on it in `R ∪ C` (`walk_first_hit`).  A member of `C` lies in `O`, so the
walk enters it with an arrowhead.  Let `u` be the vertex before `w` (`walk_split_last`).
If `u = a`, the edge `a → w` is either deleted (`w ∈ R`) or makes `w` a non-ancestral
collider connected to `a` (`w ∈ C`); `w → a` closes a cycle; and `a ↔ w` gives, through the
collider path of `w`, all of whose vertices lie in `L` (`collider_chain_allowed`), an
augmented edge from `a` to a causal root, which no valid set blocks
(`treatment_cannot_augment_to_root`).  This is the only use of the valid set.  If `u ≠ a`,
the edge `u → w` puts the non-collider `u` into `P` or `pa(C)`; an arrowhead at `u` makes
`u` an ancestor of `a` or of `O` (`head_out_ancestor`), hence eligible, hence
collider-eligible (an ancestor of a separated member of `O` that were connected to `a`
would connect that member), and `u ↔ w` then puts `u` into `C`, before `w`.

*Lemma B.7.*  An N-node is eligible, outside `O` and a spouse of `R ∪ C`, so it is not
collider-eligible: it is non-ancestral and connected to `a` given `L`.  Its descendants are
connected to `a` given `L` (`connected_extend_descendant`).  Connection given `L` implies
connection given `O` (`connected_runge_of_allowed`): non-colliders of an `L`-active walk are
outside `O`, colliders reach `a` or `P`, and a collider that reaches only `a` is replaced by
the directed route from `a` (`reroute_walk`).
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open CtfLean.MActiveWalks NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

/-! ## Walks -/

theorem list_nil_or_snoc : ∀ l : List V, l = [] ∨ ∃ front u, l = front ++ [u]
  | [] => .inl rfl
  | x :: rest => by
    rcases list_nil_or_snoc rest with h | ⟨front, u, h⟩
    · exact .inr ⟨[], x, by simp [h]⟩
    · exact .inr ⟨x :: front, u, by simp [h]⟩

/-- The prefix of a walk up to its first vertex with property `P`, with the junction condition
at that vertex when it is internal. -/
theorem walk_first_hit {ok : V → Bool → Bool → Prop} {P : V → Prop} {s t : V} {m b : Bool}
    {inside : List V} (walk : MixedWalk g ok s m t b inside) (target : P t) :
    ∃ w i front, P w ∧ (∀ v ∈ front, ¬ P v) ∧ MixedWalk g ok s m w i front ∧
      ((w = t ∧ i = b) ∨ ∃ o, ok w i o) := by
  classical
  induction walk with
  | edge mark =>
    exact ⟨_, _, [], target, fun _ h => (List.not_mem_nil h).elim, .edge mark, .inl ⟨rfl, rfl⟩⟩
  | @prepend _ u _ _ incoming outgoing _ _ mark turn _ ih =>
    by_cases here : P u
    · exact ⟨u, incoming, [], here, fun _ h => (List.not_mem_nil h).elim, .edge mark,
        .inr ⟨outgoing, turn⟩⟩
    · obtain ⟨w, i, front, hw, clear, prefixWalk, last⟩ := ih target
      refine ⟨w, i, u :: front, hw, ?_, .prepend mark turn prefixWalk, last⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact here
      · exact clear v hv

/-- Split a walk before its last edge. -/
theorem walk_split_last {ok : V → Bool → Bool → Prop} {s t u : V} {m b : Bool} :
    ∀ {front : List V}, MixedWalk g ok s m t b (front ++ [u]) →
      ∃ i o, MixedWalk g ok s m u i front ∧ ok u i o ∧ markedEdge g u o t b := by
  intro front
  induction front generalizing s m with
  | nil =>
    intro walk
    rw [List.nil_append] at walk
    cases walk with
    | prepend mark turn rest =>
      cases rest with
      | edge last => exact ⟨_, _, .edge mark, turn, last⟩
  | cons v front ih =>
    intro walk
    rw [List.cons_append] at walk
    cases walk with
    | prepend mark turn rest =>
      obtain ⟨i, o, pre, here, last⟩ := ih rest
      exact ⟨i, o, .prepend mark turn pre, here, last⟩

/-- An active walk that starts with a tail reaches its other endpoint, or its start is an
ancestor of the conditioning set. -/
theorem walk_tail_start {cond : V → Prop} {x t : V} {m b : Bool} {inside : List V}
    (walk : MixedWalk g (ActiveAt g cond) x m t b inside) (tail : m = false) :
    Ancestor g.directed x t ∨ AncestorOfCondition g cond x := by
  induction walk with
  | edge mark =>
    subst tail
    rcases mark with ⟨_, _, e⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact .inl (.tail (.refl _) e)
    · cases h
    · cases h
  | @prepend _ _ _ _ incoming outgoing _ _ mark turn _ ih =>
    subst tail
    rcases mark with ⟨_, hin, e⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · subst hin
      cases outgoing with
      | true =>
        obtain ⟨c, hc, anc⟩ := turn.1 ⟨rfl, rfl⟩
        exact .inr ⟨c, hc, ancestor_trans (.tail (.refl _) e) anc⟩
      | false =>
        rcases ih rfl with anc | ⟨c, hc, anc⟩
        · exact .inl (ancestor_trans (.tail (.refl _) e) anc)
        · exact .inr ⟨c, hc, ancestor_trans (.tail (.refl _) e) anc⟩
    · cases h
    · cases h

/-- A vertex left by an arrowhead on an active walk from `s` is an ancestor of `s` or of the
conditioning set. -/
theorem head_out_ancestor {cond : V → Prop} {s u : V} {m i : Bool} {front : List V}
    (pre : MixedWalk g (ActiveAt g cond) s m u i front) (turn : ActiveAt g cond u i true) :
    Ancestor g.directed u s ∨ AncestorOfCondition g cond u := by
  cases i with
  | true => exact .inr (turn.1 ⟨rfl, rfl⟩)
  | false => exact walk_tail_start pre.reverse_active rfl

/-- A directed route as a walk whose internal vertices are non-colliders. -/
theorem directed_walk {ok : V → Bool → Bool → Prop} {x t : V}
    (turns : ∀ v, Ancestor g.directed x v → ok v true false)
    (path : Ancestor g.directed x t) (different : x ≠ t) :
    ∃ inside, MixedWalk g ok x false t true inside := by
  induction path with
  | refl => exact (different rfl).elim
  | @tail p _ before edge ih =>
    by_cases same : x = p
    · subst same
      exact ⟨[], .edge (.inl ⟨rfl, rfl, edge⟩)⟩
    · obtain ⟨inside, walk⟩ := ih same
      exact ⟨inside ++ [p], walk.join (turns p before) (.edge (.inl ⟨rfl, rfl, edge⟩))⟩

/-- Extend a connection by a directed route whose vertices are not conditioned on. -/
theorem connected_extend_descendant {cond : V → Prop} {s u t : V}
    (connected : MConnected g cond s u) (path : Ancestor g.directed u t)
    (outside : ∀ v, Ancestor g.directed u v → ¬ cond v) (different : s ≠ t) :
    MConnected g cond s t := by
  by_cases same : u = t
  · subst same
    exact connected
  · obtain ⟨i, _, _, walk, _⟩ := connected
    obtain ⟨_, armWalk⟩ := directed_walk (ok := ActiveAt g cond)
      (fun v hv => ⟨fun h => (by cases h.2), fun _ => outside v hv⟩) path same
    exact (active_walk_iff_mconnected g cond s t different).mp
      ⟨i, true, _, walk.join ⟨fun h => (by cases h.2), fun _ => outside u (.refl u)⟩ armWalk⟩

/-- The junction condition of a walk whose colliders may instead reach the start `s`. -/
def ReroutableAt (g : Diagram V) (s : V) (cond : V → Prop) (v : V) (i o : Bool) : Prop :=
  (i = true ∧ o = true → Ancestor g.directed v s ∨ AncestorOfCondition g cond v) ∧
    (¬ (i = true ∧ o = true) → ¬ cond v)

/-- A collider that reaches the start `s` but not the conditioning set is replaced by the
directed route from `s`. -/
theorem reroute_walk {cond : V → Prop} {s x t : V} {m b : Bool} {inside : List V}
    (walk : MixedWalk g (ReroutableAt g s cond) x m t b inside) :
    (∃ inside', MixedWalk g (ActiveAt g cond) x m t b inside') ∨
      ∃ m' inside', MixedWalk g (ActiveAt g cond) s m' t b inside' := by
  induction walk with
  | edge mark => exact .inl ⟨[], .edge mark⟩
  | @prepend _ u _ _ incoming outgoing _ _ mark turn _ ih =>
    rcases ih with ⟨inside', suffix⟩ | done
    · by_cases active : ActiveAt g cond u incoming outgoing
      · exact .inl ⟨u :: inside', .prepend mark active suffix⟩
      · have heads : incoming = true ∧ outgoing = true := by
          refine Classical.byContradiction fun notHeads => ?_
          exact active ⟨fun h => (notHeads h).elim, fun _ => turn.2 notHeads⟩
        have noCond : ¬ AncestorOfCondition g cond u := fun h =>
          active ⟨fun _ => h, fun nh => (nh heads).elim⟩
        have toS : Ancestor g.directed u s := (turn.1 heads).resolve_right noCond
        right
        by_cases same : u = s
        · subst same
          exact ⟨outgoing, inside', suffix⟩
        · obtain ⟨_, armWalk⟩ := directed_walk (ok := ActiveAt g cond)
            (fun v hv => ⟨fun h => (by cases h.2), fun _ hc => noCond ⟨v, hc, hv⟩⟩) toS same
          exact ⟨true, _, armWalk.reverse_active.join
            ⟨fun h => (by cases h.1), fun _ hc => noCond ⟨u, hc, .refl u⟩⟩ suffix⟩
    · exact .inr done

/-! ## Collider paths -/

theorem collider_path_refines {old new : V → Prop} {s t : V} {i o : Bool} {inside : List V}
    (path : ColliderPath g old s i t o inside) (refine : ∀ v ∈ inside, new v) :
    ColliderPath g new s i t o inside := by
  induction path with
  | single ne edge => exact .single ne edge
  | prepend ne₁ ne₂ fresh edge _ _ ih =>
    exact .prepend ne₁ ne₂ fresh edge (refine _ List.mem_cons_self)
      (ih (fun v hv => refine v (List.mem_cons_of_mem _ hv)))

/-- A collider path with arrowheads at both ends uses only bidirected edges, which the proper
back-door graph keeps. -/
theorem collider_path_to_backdoor {roots ok : V → Prop} {x t : V} {i o : Bool}
    {inside : List V} (path : ColliderPath g ok x i t o inside) (hi : i = true)
    (ho : o = true) : ColliderPath (backdoor g a roots) ok x i t o inside := by
  induction path with
  | single ne edge =>
    subst hi
    subst ho
    rcases edge with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, e⟩
    · cases h
    · cases h
    · exact .single ne (.inr (.inr ⟨rfl, rfl, e⟩))
  | prepend ne₁ ne₂ fresh edge okHere _ ih =>
    subst hi
    rcases edge with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, e⟩
    · cases h
    · cases h
    · exact .prepend ne₁ ne₂ fresh (.inr (.inr ⟨rfl, rfl, e⟩)) okHere (ih rfl ho)

theorem collider_walk_active {cond : V → Prop} {s t : V} {i o : Bool} {inside : List V}
    (walk : ColliderWalk g cond s i t o inside) :
    MixedWalk g (ActiveAt g cond) s i t o inside := by
  induction walk with
  | single edge => exact .edge edge
  | prepend edge member _ ih =>
    exact .prepend edge ⟨fun _ => ⟨_, member, .refl _⟩, fun h => (h ⟨rfl, rfl⟩).elim⟩ ih

/-- A collider path from a collider-eligible vertex that `a` reaches through a collider walk
inside `L` lies inside `L`: each vertex is connected to `a` given `L`, hence ancestral. -/
theorem collider_chain_allowed {u r : V} {i i₀ o₀ : Bool} {inside : List V}
    (reach : ∃ front, ColliderWalk g (AllowedAncestral g a y) a i u true front)
    (eligibleU : EligibleCollider g a y u)
    (path : ColliderPath g (EligibleCollider g a y) u i₀ r o₀ inside) (start : i₀ = true) :
    AllowedAncestral g a y u ∧ ∀ v ∈ inside, AllowedAncestral g a y v := by
  have allowedOf : ∀ {x : V}, (∃ front, ColliderWalk g (AllowedAncestral g a y) a i x true front) →
      EligibleCollider g a y x → AllowedAncestral g a y x := by
    rintro x ⟨front, walk⟩ eligible
    refine ⟨eligible.1, ?_⟩
    rcases eligible.2 with h | h
    · exact h
    · exact (h ((active_walk_iff_mconnected g _ a x (Ne.symm eligible.1.1)).mp
        ⟨i, true, front, collider_walk_active walk⟩)).elim
  induction path with
  | single _ _ => exact ⟨allowedOf reach eligibleU, fun v hv => (List.not_mem_nil hv).elim⟩
  | prepend _ _ _ edge okNext _ ih =>
    subst start
    have here := allowedOf reach eligibleU
    obtain ⟨_, walk⟩ := reach
    obtain ⟨next, later⟩ := ih ⟨_, walk.join rfl here (.single edge)⟩ okNext rfl
    refine ⟨here, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact next
    · exact later v hv

/-! ## Membership in Runge's set -/

theorem parent_core_of_root_parent {u w : V} (root : CausalRoot g a y w)
    (edge : g.directed u w) (notA : u ≠ a) (notRoot : ¬ CausalRoot g a y u) :
    ParentCore g a y u := by
  refine ⟨⟨notA, ?_⟩, w, root, edge⟩
  intro c cRoot reaches
  exact notRoot ⟨notA, ancestor_trans cRoot.2.1 reaches,
    ancestor_trans (.tail (.refl u) edge) root.2.2⟩

theorem eligible_of_reaches {rank : V → Nat} (order : Ranking g rank) {u : V} (notA : u ≠ a)
    (reaches : Ancestor g.directed u a ∨ AncestorOfCondition g (Runge g a y) u) :
    Eligible g a y u := by
  refine ⟨notA, ?_⟩
  intro c cRoot fromC
  rcases reaches with toA | ⟨o, ho, toO⟩
  · have lt := proper_ancestor_rank_lt order cRoot.2.1 (Ne.symm cRoot.1)
    have le := ancestor_rank_le order (ancestor_trans fromC toA)
    omega
  · exact (runge_is_eligible order ho).2 c cRoot (ancestor_trans fromC toO)

/-- An eligible vertex that reaches `a` or `O` satisfies Runge's collider condition: if it is
not ancestral, the member of `O` it reaches is separated from `a` given `L`, and so is it. -/
theorem eligible_collider_of_reaches {rank : V → Nat} (order : Ranking g rank) {u : V}
    (eligible : Eligible g a y u)
    (reaches : Ancestor g.directed u a ∨ AncestorOfCondition g (Runge g a y) u) :
    EligibleCollider g a y u := by
  refine ⟨eligible, ?_⟩
  by_cases ancestral : Ancestral g a y u
  · exact .inl ancestral
  · right
    rcases reaches with toA | ⟨o, ho, toO⟩
    · exact (ancestral (.inl toA)).elim
    · have oNot : ¬ Ancestral g a y o := fun h =>
        ancestral (h.imp (ancestor_trans toO) (ancestor_trans toO))
      have oSep : MSeparated g (AllowedAncestral g a y) a o := by
        rcases (runge_member_is_collider_eligible order ho).2 with h | h
        · exact (oNot h).elim
        · exact h
      intro linked
      exact oSep (connected_extend_descendant linked toO
        (fun v hv member => ancestral (member.2.imp (ancestor_trans hv) (ancestor_trans hv)))
        (fun same => (runge_is_eligible order ho).1 same.symm))

/-- A collider-eligible spouse of a causal root or of a Runge collider is a Runge collider. -/
theorem runge_collider_of_spouse {u w : V} (eligibleU : EligibleCollider g a y u)
    (spouse : markedEdge g u true w true)
    (hit : CausalRoot g a y w ∨ RungeColliders g a y w) : RungeColliders g a y u := by
  have notRootU : ∀ r, CausalRoot g a y r → u ≠ r := by
    intro r root same
    subst same
    exact eligibleU.1.2 u root (.refl u)
  rcases hit with root | collider
  · exact ⟨eligibleU, w, root, [], .single (notRootU w root) spouse⟩
  · obtain ⟨r, root, inside, path⟩ := collider.2
    obtain ⟨_, _, rest, simple, hi, ho⟩ := simplify_collider_walk
      (.prepend spouse collider.1 (ColliderPath.walk path)) (notRootU r root)
    have hi' := hi rfl
    have ho' := ho rfl
    subst hi'
    subst ho'
    exact ⟨eligibleU, r, root, rest, simple⟩

/-! ## The blocking conjunct of Runge's Theorem 1 -/

theorem ancestral_in_closure {z : V → Prop} {v : V} (ancestral : Ancestral g a y v) :
    AncestorClosure (backdoor g a (CausalRoot g a y)) a y z v := by
  rcases ancestral with toA | toY
  · rcases ancestor_or_to_treatment (a := a) (witnessRoots := CausalRoot g a y) toA with h | h
    · exact ⟨a, .inl rfl, h⟩
    · exact ⟨a, .inl rfl, h⟩
  · rcases ancestor_or_to_treatment (a := a) (witnessRoots := CausalRoot g a y) toY with h | h
    · exact ⟨y, .inr (.inl rfl), h⟩
    · exact ⟨a, .inl rfl, h⟩

/-- The walk cannot reach `R ∪ C` directly from the treatment. -/
theorem treatment_edge_impossible {rank : V → Nat} (order : Ranking g rank)
    (different : a ≠ y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    {w : V} {m i : Bool} (mark : markedEdge (backdoor g a (CausalRoot g a y)) a m w i)
    (hit : CausalRoot g a y w ∨ RungeColliders g a y w)
    (arrival : RungeColliders g a y w → i = true) : False := by
  rcases mark with ⟨_, _, e⟩ | ⟨_, hi, e⟩ | ⟨_, _, e⟩
  · have notRoot : ¬ CausalRoot g a y w := by
      rcases e.2 with h | h
      · exact (h rfl).elim
      · exact h
    have collider := hit.resolve_left notRoot
    rcases collider.1.2 with ancestral | separated
    · rcases ancestral with toA | toY
      · have lt := order e.1
        have le := ancestor_rank_le order toA
        omega
      · exact notRoot ⟨collider.1.1.1, .tail (.refl a) e.1, toY⟩
    · exact separated ⟨false, true, [], .edge (.inl ⟨rfl, rfl, e.1⟩),
        by simp [collider.1.1.1.symm]⟩
  · rcases hit with root | collider
    · have lt := proper_ancestor_rank_lt order root.2.1 (Ne.symm root.1)
      have le := order e.1
      omega
    · cases hi.symm.trans (arrival collider)
  · have closeA : AncestorClosure (backdoor g a (CausalRoot g a y)) a y z a :=
      ⟨a, .inl rfl, .refl a⟩
    rcases hit with root | collider
    · exact treatment_cannot_augment_to_root order different (augmented_characterization _)
        zAllowed zValid root ⟨closeA, ancestral_in_closure (.inr root.2.2), true, true, [],
          .single (Ne.symm root.1) (.inr (.inr ⟨rfl, rfl, e⟩))⟩
    · obtain ⟨r, root, inside, path⟩ := collider.2
      have spouse : markedEdge g a true w true := .inr (.inr ⟨rfl, rfl, e⟩)
      obtain ⟨allowedW, allowedInside⟩ :=
        collider_chain_allowed ⟨[], .single spouse⟩ collider.1 path rfl
      have pathL : ColliderPath g (AllowedAncestral g a y) a true r true (w :: inside) :=
        .prepend (Ne.symm collider.1.1.1) (Ne.symm root.1)
          (fun member => (allowedInside a member).1.1 rfl) spouse allowedW
          (collider_path_refines path allowedInside)
      have pathH := collider_weaken (collider_path_to_backdoor (a := a)
        (roots := CausalRoot g a y) pathL rfl rfl) (fun v hv => ancestral_in_closure (z := z) hv.2)
      exact treatment_cannot_augment_to_root order different (augmented_characterization _)
        zAllowed zValid root
        ⟨closeA, ancestral_in_closure (.inr root.2.2), true, true, w :: inside, pathH⟩

theorem reach_of_head {cond : V → Prop} {u : V} {m i : Bool} {front : List V}
    (pre : MixedWalk (backdoor g a (CausalRoot g a y))
      (ActiveAt (backdoor g a (CausalRoot g a y)) cond) a m u i front)
    (turn : ActiveAt (backdoor g a (CausalRoot g a y)) cond u i true) :
    Ancestor g.directed u a ∨ AncestorOfCondition g cond u := by
  rcases head_out_ancestor pre turn with h | ⟨c, hc, h⟩
  · exact .inl (backdoor_ancestor_to_original h)
  · exact .inr ⟨c, hc, backdoor_ancestor_to_original h⟩

/-- No `O`-active walk from `a` in the proper back-door graph reaches `R ∪ C` for the first
time at `w`, entering a member of `C` with an arrowhead. -/
theorem runge_no_first_hit {rank : V → Nat} (order : Ranking g rank) (different : a ≠ y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    {w : V} {m i : Bool} {front : List V}
    (pre : MixedWalk (backdoor g a (CausalRoot g a y))
      (ActiveAt (backdoor g a (CausalRoot g a y)) (Runge g a y)) a m w i front)
    (hit : CausalRoot g a y w ∨ RungeColliders g a y w)
    (clear : ∀ v ∈ front, ¬ (CausalRoot g a y v ∨ RungeColliders g a y v))
    (arrival : RungeColliders g a y w → i = true) : False := by
  rcases list_nil_or_snoc front with rfl | ⟨front, u, rfl⟩
  · cases pre with
    | edge mark => exact treatment_edge_impossible order different zAllowed zValid mark hit arrival
  · obtain ⟨_, _, pre', turn, last⟩ := walk_split_last pre
    have notHit := clear u (by simp)
    by_cases atA : u = a
    · rw [atA] at last
      exact treatment_edge_impossible order different zAllowed zValid last hit arrival
    · rcases last with ⟨ho, _, e⟩ | ⟨ho, hi, e⟩ | ⟨ho, hi, e⟩
      · subst ho
        have notO : ¬ Runge g a y u := turn.2 (fun h => by cases h.2)
        rcases hit with root | collider
        · exact notO (.inl (parent_core_of_root_parent root e.1 atA (fun h => notHit (.inl h))))
        · exact notO (.inr (.inr ⟨w, collider, e.1⟩))
      · subst ho
        rcases hit with root | collider
        · rcases reach_of_head pre' turn with toA | ⟨o, ho, toO⟩
          · have lt := proper_ancestor_rank_lt order root.2.1 (Ne.symm root.1)
            have l1 := order e.1
            have l2 := ancestor_rank_le order toA
            omega
          · exact (runge_is_eligible order ho).2 w root
              (ancestor_trans (.tail (.refl w) e.1) toO)
        · cases hi.symm.trans (arrival collider)
      · subst ho
        subst hi
        have reaches := reach_of_head pre' turn
        have eligibleU := eligible_of_reaches order atA reaches
        have colliderU := eligible_collider_of_reaches order eligibleU reaches
        exact notHit (.inr (runge_collider_of_spouse colliderU (.inr (.inr ⟨rfl, rfl, e⟩)) hit))

/-- **Runge (2021), Theorem 1, blocking conjunct.**  If some eligible set blocks every proper
back-door path, Runge's set does. -/
theorem runge_blocks_of_valid {rank : V → Nat} (order : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y := by
  rintro ⟨_, _, _, walk, _⟩
  have yRoot : CausalRoot g a y y := y_in_causal_roots different causal
  obtain ⟨_, _, _, hit, clear, pre, junction⟩ :=
    walk_first_hit (P := fun v => CausalRoot g a y v ∨ RungeColliders g a y v) walk (.inl yRoot)
  refine runge_no_first_hit order different zAllowed zValid pre hit clear ?_
  intro collider
  rcases junction with ⟨atY, _⟩ | ⟨_, turn⟩
  · exact (collider.1.1.2 y yRoot (by rw [atY]; exact .refl y)).elim
  · refine Classical.byContradiction fun notHead => ?_
    exact turn.2 (fun h => notHead h.1) (.inr (.inl collider))

/-! ## Runge's Lemma B.7 -/

/-- A vertex that reaches a causal root without descending from one reaches `a` or `P`. -/
theorem reaches_parent_core {u t : V} (safe : SafeVertex g (CausalRoot g a y) u)
    (path : Ancestor g.directed u t) (root : CausalRoot g a y t) :
    Ancestor g.directed u a ∨ ∃ p, ParentCore g a y p ∧ Ancestor g.directed u p := by
  induction path with
  | refl => exact (safe _ root (.refl _)).elim
  | @tail q _ before edge ih =>
    by_cases qA : q = a
    · left
      rw [← qA]
      exact before
    · by_cases qRoot : CausalRoot g a y q
      · exact ih qRoot
      · exact .inr ⟨q, parent_core_of_root_parent root edge qA qRoot, before⟩

theorem collider_reaches_of_allowed (different : a ≠ y) (causal : Ancestor g.directed a y)
    {x : V} (anc : AncestorOfCondition g (AllowedAncestral g a y) x) :
    Ancestor g.directed x a ∨ AncestorOfCondition g (Runge g a y) x := by
  obtain ⟨_, hl, toL⟩ := anc
  have safe : SafeVertex g (CausalRoot g a y) x := fun c root fromC =>
    hl.1.2 c root (ancestor_trans fromC toL)
  rcases hl.2 with toA | toY
  · exact .inl (ancestor_trans toL toA)
  · rcases reaches_parent_core safe (ancestor_trans toL toY) (y_in_causal_roots different causal)
      with toA | ⟨p, parent, toP⟩
    · exact .inl toA
    · exact .inr ⟨p, .inl parent, toP⟩

theorem not_runge_of_connected {rank : V → Nat} (order : Ranking g rank) {x : V}
    (connected : MConnected g (AllowedAncestral g a y) a x)
    (notAllowed : ¬ AllowedAncestral g a y x) : ¬ Runge g a y x := by
  intro member
  have collider := runge_member_is_collider_eligible order member
  rcases collider.2 with anc | sep
  · exact notAllowed ⟨collider.1, anc⟩
  · exact sep connected

/-- Connection to the treatment given Runge's eligible ancestors `L` implies connection given
Runge's set. -/
theorem connected_runge_of_allowed {rank : V → Nat} (order : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y) {v : V} (aNotV : a ≠ v)
    (linked : MConnected g (AllowedAncestral g a y) a v) : MConnected g (Runge g a y) a v := by
  classical
  obtain ⟨m, b, inside, walk, _⟩ := linked
  have rerouted : MixedWalk g (ReroutableAt g a (Runge g a y)) a m v b inside := by
    apply walk.mapInterior
    intro x member _ _ turn
    refine ⟨fun heads => collider_reaches_of_allowed different causal (turn.1 heads),
      fun notHeads => ?_⟩
    have notAllowed := turn.2 notHeads
    by_cases atA : x = a
    · exact fun h => (runge_is_eligible order h).1 atA
    · obtain ⟨i', _, front, _, _, prefixWalk, _, _⟩ := walk.split member
      exact not_runge_of_connected order
        ((active_walk_iff_mconnected g _ a x (Ne.symm atA)).mp ⟨m, i', front, prefixWalk⟩)
        notAllowed
  rcases reroute_walk rerouted with ⟨inside', active⟩ | ⟨m', inside', active⟩
  · exact (active_walk_iff_mconnected g _ a v aNotV).mp ⟨m, b, inside', active⟩
  · exact (active_walk_iff_mconnected g _ a v aNotV).mp ⟨m', b, inside', active⟩

/-- **Runge (2021), Lemma B.7.**  Every descendant of an excluded boundary vertex (an N-node)
is connected to the treatment given Runge's set. -/
theorem runge_descendant_connected {rank : V → Nat} (order : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    {n v : V} (excluded : ExcludedBoundary g a y n) (route : Ancestor g.directed n v) :
    MConnected g (Runge g a y) a v := by
  classical
  obtain ⟨eligibleN, notRunge, p, pHit, spouse⟩ := excluded
  have notCollider : ¬ EligibleCollider g a y n := by
    intro collider
    have flipped : markedEdge g n true p true := by
      rcases spouse with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, e⟩
      · cases h
      · cases h
      · exact .inr (.inr ⟨rfl, rfl, e.symm⟩)
    exact notRunge (.inr (.inl (runge_collider_of_spouse collider flipped pHit)))
  have notAncestral : ¬ Ancestral g a y n := fun h => notCollider ⟨eligibleN, .inl h⟩
  have linkedN : MConnected g (AllowedAncestral g a y) a n := by
    refine Classical.byContradiction fun separated => ?_
    exact notCollider ⟨eligibleN, .inr separated⟩
  have outside : ∀ x, Ancestor g.directed n x → ¬ AllowedAncestral g a y x :=
    fun x hx member => notAncestral (member.2.imp (ancestor_trans hx) (ancestor_trans hx))
  have aNotV : a ≠ v := by
    intro same
    apply notAncestral
    left
    rw [same]
    exact route
  exact connected_runge_of_allowed order different causal aNotV
    (connected_extend_descendant linkedN route outside aNotV)

#print axioms runge_blocks_of_valid
#print axioms runge_descendant_connected

end NPAdjustment.ConditionII
