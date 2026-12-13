module
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.LocalColliders

/-! # Restricted R1 with a same-regime adjacency witness

Appendix G, Algorithm 3 of Liu et al., arXiv:2612.10686v1.
In one regime, the A–B witness enters B, and the A,G separator contains
B. Any inducing witness for B–G in that same regime must leave B.
Otherwise the two witnesses join in the collider augmentation of the
query's anterior graph. https://arxiv.org/pdf/2612.10686v1#page=35 -/

namespace OpenCausalScience.Papers.LiuEtAl2026MILCS.IntegratedR1

open MixedGraph InducingWitnesses
open InterventionProjection (cutHeads)

@[expose] public section

variable {n : Nat}

private theorem ancestor_in_query_anterior {G : MixedGraph n}
    {X Y S : Fin n → Bool} {v w : Fin n}
    (ancestor : IsAncestor G v w) (relevant : G.queryAnterior X Y S w = true) :
    G.queryAnterior X Y S v = true := by
  apply (G.anterior_iff _ v).mpr
  apply ancestor.to_anterior.trans
  intro u member
  have same : u = w := by simpa using member
  subst u
  exact (G.anterior_iff _ w).mp relevant

/-- Two same-regime inducing paths entering B contradict the
separation of A and G when B is in the conditioning set. -/
theorem no_two_incoming_witnesses {G : MixedGraph n} {a b g : Fin n}
    (different : a ≠ g) {S : Fin n → Bool}
    (outsideA : S a = false) (outsideG : S g = false) (includedB : S b = true)
    (separated : ¬ G.WalkConnected (· == a) (· == g) S)
    {markA markG : Bool}
    (first : InducingPath G a markA b true) (second : InducingPath G b true g markG) :
    False := by
  let X : Fin n → Bool := (· == a)
  let Y : Fin n → Bool := (· == g)
  let A := G.queryAnterior X Y S
  have keepA : A a = true := (G.anterior_iff _ _).mpr (.seed (by simp [X]))
  have keepG : A g = true := (G.anterior_iff _ _).mpr (.seed (by simp [Y]))
  have keepB : A b = true := relevant_condition includedB
  have firstWalk := first.to_colliderWalk keepA keepB (fun _ h =>
    h.elim (fun h => ancestor_in_query_anterior h keepA) (fun h => ancestor_in_query_anterior h keepB))
  have secondWalk := second.to_colliderWalk keepB keepG (fun _ h =>
    h.elim (fun h => ancestor_in_query_anterior h keepB) (fun h => ancestor_in_query_anterior h keepG))
  have edge : G.colliderAugmented A a g = true :=
    (G.collider_augmented_iff _ _ _).mpr ⟨different, markA, markG, .join firstWalk secondWalk⟩
  have sameA {v} (member : X v = true) : v = a := by simpa [X] using member
  have sameG {v} (member : Y v = true) : v = g := by simpa [Y] using member
  have sepAug := (G.no_walkConnected_iff_augmented_separated X Y S
    (fun _ h => (sameA h).symm ▸ outsideA) (fun _ h => (sameG h).symm ▸ outsideG)
    (fun v h => by simp [Y, sameA h, different])).mp separated
  exact sepAug g (by simp [Y])
    (.step (.seed (by simp [X])) (fun h => Bool.false_ne_true (outsideA.symm.trans h)) edge)

/-- With a B–G witness in the same regime, R1 gives a tail at B and
a head at G on one inducing path in that regime. -/
theorem same_regime_r1_path {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {target S : Fin n → Bool} {a b g : Fin n} (aNeG : a ≠ g) (bNeG : b ≠ g)
    (outsideA : S a = false) (outsideG : S g = false) (includedB : S b = true)
    (separated : ¬ (cutHeads G target).WalkConnected (· == a) (· == g) S)
    {markA : Bool} (left : InducingPath (cutHeads G target) a markA b true)
    (right : ∃ p q, InducingPath (cutHeads G target) b p g q) :
    InducingPath (cutHeads G target) b false g true := by
  obtain ⟨p, q, witness⟩ := right
  cases p with
  | true =>
    exact (no_two_incoming_witnesses aNeG outsideA outsideG includedB separated left witness).elim
  | false =>
    cases q with
    | true => exact witness
    | false =>
      exact (opposite_ancestors_impossible strict bNeG
        (ancestor_of_left_tail strict noLines (inducing_path_before_cut witness))
        (ancestor_of_right_tail strict noLines (inducing_path_before_cut witness))).elim


/-- Phase I R1 and the verified restriction of Phase II R1.
Both adjacency witnesses are from the separating regime. -/
theorem same_regime_r1_sound {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {target S : Fin n → Bool} {a b g : Fin n} (aNeG : a ≠ g) (bNeG : b ≠ g)
    (outsideA : S a = false) (outsideG : S g = false) (includedB : S b = true)
    (separated : ¬ (cutHeads G target).WalkConnected (· == a) (· == g) S)
    {markA : Bool} (left : InducingPath (cutHeads G target) a markA b true)
    (right : ∃ p q, InducingPath (cutHeads G target) b p g q) :
    InducingPath G b false g true :=
  inducing_path_before_cut (same_regime_r1_path strict noLines aNeG bNeG
    outsideA outsideG includedB separated left right)

/-- The original-direct-edge case of Appendix G. It suffices to
know the right endpoint was untreated. The left path proves B
was untreated and the original direct adjacency then survives.
The source argues for the right endpoint's status using minimality
of the recorded separator and nonancestry of B toward A. -/
theorem direct_r1_sound_of_untreated_right {G : MixedGraph n}
    (noLines : ∀ u v, G.edge u false v false = false)
    {target S : Fin n → Bool} {a b g : Fin n} (aNeG : a ≠ g) (bNeG : b ≠ g)
    (outsideA : S a = false) (outsideG : S g = false) (includedB : S b = true)
    (separated : ¬ (cutHeads G target).WalkConnected (· == a) (· == g) S)
    {markA p q : Bool} (left : InducingPath (cutHeads G target) a markA b true)
    (rightFree : target g = false) (original : G.edge b p g q = true) :
    G.edge b false g true = true := by
  have cut := edge_preserved_at_untreated_pair (untreated_at_last_head left) rightFree original
  cases p with
  | true =>
    exact (no_two_incoming_witnesses aNeG outsideA outsideG includedB separated left
      ⟨[], .edge cut, by simp [bNeG]⟩).elim
  | false =>
    cases q with
    | true => exact original
    | false => exact (Bool.false_ne_true ((noLines b g).symm.trans original)).elim

/-- The direct-edge case for the same-regime restriction, including
Phase I R1 on retained edges. The right-hand inducing witness,
after orienting it, establishes the untreated right endpoint. -/
theorem same_regime_r1_direct {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {target S : Fin n → Bool} {a b g : Fin n} (aNeG : a ≠ g) (bNeG : b ≠ g)
    (outsideA : S a = false) (outsideG : S g = false) (includedB : S b = true)
    (separated : ¬ (cutHeads G target).WalkConnected (· == a) (· == g) S)
    {markA p q : Bool} (left : InducingPath (cutHeads G target) a markA b true)
    (right : ∃ p q, InducingPath (cutHeads G target) b p g q)
    (original : G.edge b p g q = true) : G.edge b false g true = true :=
  direct_r1_sound_of_untreated_right noLines aNeG bNeG outsideA outsideG includedB
    separated left (untreated_at_last_head
      (same_regime_r1_path strict noLines aNeG bNeG outsideA outsideG includedB separated left right))
    original

end

end OpenCausalScience.Papers.LiuEtAl2026MILCS.IntegratedR1
