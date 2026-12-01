module
public import OpenCausalScience.Papers.AliRichardsonSpirtes2009.EquivalenceNecessary
public import OpenCausalScience.Papers.WangQinZhou2023.DiscriminatingRule

/-! # Minimal collider paths in equivalent maximal ancestral graphs

This companion gives the unshielded part of the necessity argument of
Theorem 2.1 and the subsequence argument that reduces minimal-path
invariance to preservation of collider status on minimal paths.
-/

namespace OpenCausalScience.Papers.ZhaoEtAl2005

open WangQinZhou2023.DiscriminatingRule AliRichardsonSpirtes2009
open Zhang2008OrientationRules.DiscriminatingPaths
open Zhang2008OrientationRules.Orientations (AncestralMarks Directed)

@[expose] public section

variable {n : Nat}

/-- The part of a collider chain for which every interior triple is
unshielded. Occurrence in a simple path is a separate condition. -/
inductive UnshieldedChain (G : MarkedGraph n) : List (Fin n) → Fin n → Fin n → Prop where
  | edge {a b} : G.adjacent a b = true → UnshieldedChain G [] a b
  | extend {preceding : List (Fin n)} {a b c} : UnshieldedChain G preceding a b →
      G.UnshieldedCollider a b c → UnshieldedChain G (preceding ++ [a]) b c

theorem UnshieldedChain.transfer {G H : MarkedGraph n} (gMax : G.HasSeparators)
    (hMax : H.HasSeparators) (equiv : G.SameSeparations H)
    {preceding : List (Fin n)} {a b} (chain : UnshieldedChain G preceding a b) :
    UnshieldedChain H preceding a b := by
  induction chain with
  | edge adjacent =>
    exact .edge ((equivalent_adjacencies gMax hMax equiv _ _).symm.trans adjacent)
  | extend _ triple ih =>
    exact .extend ih ((equivalent_unshielded_colliders gMax hMax equiv _ _ _).mp triple)

theorem UnshieldedChain.toColliderChain {G : MarkedGraph n}
    {preceding : List (Fin n)} {a b} (chain : UnshieldedChain G preceding a b) :
    ColliderChain G preceding a b := by
  induction chain with
  | edge adjacent => exact .edge adjacent
  | extend _ triple ih =>
    exact .extend ih triple.2.2.2.2.2.2 triple.2.2.2.2.1

/-- Once a minimal path has an interior vertex, an endpoint edge would
be a shorter collider path. -/
theorem endpoints_nonadjacent {G : MarkedGraph n} {s t : Fin n}
    {middle : List (Fin n)} (nonempty : middle ≠ [])
    (minimal : MinimalColliderPath G s t (s :: (middle ++ [t]))) :
    G.adjacent s t = false := by
  obtain ⟨_, _, _, _, nodup, _⟩ := minimal.1
  have distinct : s ≠ t := by
    intro same
    subst t
    exact (List.nodup_cons.mp nodup).1 (by simp)
  have keepTarget := List.sublist_append_right middle [t]
  have shorter : ([s, t] : List (Fin n)).length < (s :: (middle ++ [t])).length := by
    cases middle with
    | nil => exact (nonempty rfl).elim
    | cons a rest => simp
  cases adjacent : G.adjacent s t with
  | false => rfl
  | true =>
    exact (minimal.2 [s, t] (keepTarget.cons_cons s) shorter
      ⟨[], s, rfl, rfl, by simp [distinct], .edge adjacent⟩).elim

/-- A path that discriminates for the same vertex in both MAGs has
the same last collider status. Maximality supplies a separator for the
nonadjacent endpoints, and equivalence transfers it. -/
theorem common_discriminating_status {G H : MarkedGraph n} (gMax : G.HasSeparators)
    (equiv : G.SameSeparations H) {s a b t : Fin n} {preceding : List (Fin n)}
    (distinct : s ≠ t) (absent : G.adjacent s t = false)
    (first : DiscriminatingPrefix G s t preceding a b)
    (second : DiscriminatingPrefix H s t preceding a b)
    (simple : (preceding ++ [a, b, t]).Nodup)
    (lastG : G.adjacent b t = true) (lastH : H.adjacent b t = true) :
    G.collider a b t = true ↔ H.collider a b t = true := by
  obtain ⟨cond, legal, sep⟩ := gMax s t distinct absent
  have sepH := (equiv s t cond legal).mp sep
  exact (collider_iff_outside_separator first simple lastG sep).trans
    (collider_iff_outside_separator second simple lastH sepH).symm

/-- The internal collider turns of a source discriminating prefix are
already known in the second graph. The parent orientations of the second
graph are deliberately absent from the constructors. -/
inductive MatchedPrefix (G H : MarkedGraph n) (source target : Fin n) :
    List (Fin n) → Fin n → Fin n → Prop where
  | initial {v} : G.adjacent source v = true → MatchedPrefix G H source target [] source v
  | extend {earlier : List (Fin n)} {u v w} : MatchedPrefix G H source target earlier u v →
      G.collider u v w = true → Directed G v target → G.adjacent v w = true →
      H.collider u v w = true → MatchedPrefix G H source target (earlier ++ [u]) v w

/-- Once the earlier collider turns agree, the parent edges of the
discriminating prefix transfer one at a time by the separator test. -/
theorem MatchedPrefix.transfer {G H : MarkedGraph n} (gMax : G.HasSeparators)
    (hMax : H.HasSeparators) (equiv : G.SameSeparations H) (ancestral : AncestralMarks H)
    {s t a b : Fin n} (distinct : s ≠ t) (absent : G.adjacent s t = false)
    {earlier : List (Fin n)} (matched : MatchedPrefix G H s t earlier a b)
    (simple : (earlier ++ [a, b, t]).Nodup) :
    DiscriminatingPrefix G s t earlier a b ∧ DiscriminatingPrefix H s t earlier a b := by
  have same := equivalent_adjacencies gMax hMax equiv
  induction matched with
  | initial adjacent =>
    exact ⟨.initial adjacent, .initial ((same _ _).symm.trans adjacent)⟩
  | @extend earlier u v w _ srcCollider parent adjacent dstCollider ih =>
    have sublist : (earlier ++ [u, v, t]).Sublist ((earlier ++ [u]) ++ [v, w, t]) := by
      rw [List.append_assoc]
      exact (((List.Sublist.refl [t]).cons w).cons_cons v).cons_cons u |>.append_left earlier
    have small := sublist.nodup simple
    obtain ⟨src, dst⟩ := ih small
    change G.marks v t = some (false, true) at parent
    have lastG : G.adjacent v t = true := by simp [MarkedGraph.adjacent, parent]
    have lastH : H.adjacent v t = true := (same v t).symm.trans lastG
    have agreement := common_discriminating_status gMax equiv distinct absent src dst small lastG lastH
    have incoming : H.arrowheadAt v u = true := (Bool.and_eq_true_iff.mp dstCollider).1
    have outgoing : Directed H v t := by
      obtain ⟨marks, verified⟩ := Option.isSome_iff_exists.mp lastH
      obtain ⟨near, far⟩ := marks
      cases near with
      | false =>
        cases far with
        | false =>
          have absentHead := ancestral.no_head_at_undirected verified (w := u)
          simp [incoming] at absentHead
        | true => exact verified
      | true =>
        have targetHead : H.arrowheadAt v t = true := by
          simp [MarkedGraph.arrowheadAt, verified]
        have dstTrue : H.collider u v t = true :=
          Bool.and_eq_true_iff.mpr ⟨incoming, targetHead⟩
        have srcTrue := (Bool.and_eq_true_iff.mp (agreement.mpr dstTrue)).2
        simp [MarkedGraph.arrowheadAt, parent] at srcTrue
    exact ⟨.extend src srcCollider parent adjacent,
      .extend dst dstCollider outgoing ((same _ _).symm.trans adjacent)⟩

/-- After collider status has been transferred in both directions, a shorter
candidate in the second graph has a minimal subsequence. Transferring that
subsequence back contradicts minimality in the first graph. -/
theorem minimal_path_transfer_of_collider_paths {G H : MarkedGraph n}
    (forward : ∀ {s t path}, MinimalColliderPath G s t path → ColliderPath H s t path)
    (backward : ∀ {s t path}, MinimalColliderPath H s t path → ColliderPath G s t path)
    {s t path} (minimal : MinimalColliderPath G s t path) :
    MinimalColliderPath H s t path := by
  refine ⟨forward minimal, ?_⟩
  intro q sub shorter possible
  obtain ⟨w, subs, smallest⟩ := exists_minimal_collider_subpath possible
  exact minimal.2 w (subs.trans sub) (Nat.lt_of_le_of_lt subs.length_le shorter)
    (backward smallest)

end

end OpenCausalScience.Papers.ZhaoEtAl2005
