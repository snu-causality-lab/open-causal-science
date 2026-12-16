module
public import OpenCausalScience.Papers.ZhouKocaoglu2026.TransitNodes
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.BlanketSeparator

/-! Zhou and Kocaoglu (ICML 2026), Appendix B.6 and Algorithm 8.
Rule 10 uses a certified transit witness, and Rule 11 uses a unique
source in the induced directed subgraph of eligible targets.
Algorithm 8's printed collider update also sets the two outer marks.
https://proceedings.mlr.press/v306/zhou26s.html -/

namespace OpenCausalScience.Papers.ZhouKocaoglu2026.OrientationAudit

open MixedGraph
open LiuEtAl2026MILCS.BlanketSeparator (oracleAdjacent pairAnterior)
open LiuEtAl2026MILCS.InducingWitnesses
open TransitNodes

@[expose] public section

variable {n : Nat}

private theorem anterior_of_ancestor {G : MixedGraph n} {x y u v : Fin n}
    (path : IsAncestor G u v) (included : pairAnterior G x y v = true) :
    pairAnterior G x y u = true := by
  apply (G.anterior_iff _ u).mpr
  apply path.to_anterior.trans
  intro w seed
  have equal : w = v := by simpa using seed
  subst w
  exact (G.anterior_iff _ v).mp included

/-- Rule 10. An inducing witness Z–X with a head at X would join the
transit suffix to produce a collider walk in the anterior set of Z,Y.
A separating set for Z,Y rules out that incoming mark. -/
theorem rule_ten_two_heads_force_adjacency {G : MixedGraph n} {z x y : Fin n}
    (different : z ≠ y) (xToY : IsAncestor G x y) {a b : Bool}
    (left : InducingPath G z a x true) (right : InducingPath G x true y b) :
    oracleAdjacent G z y = true := by
  let A := pairAnterior G z y
  have atZ : A z = true := (G.anterior_iff _ _).mpr (.seed (by simp))
  have atY : A y = true := (G.anterior_iff _ _).mpr (.seed (by simp))
  have atX : A x = true := anterior_of_ancestor xToY atY
  have first := left.to_colliderWalk atZ atX (fun _ path =>
    path.elim (fun h => anterior_of_ancestor h atZ) (fun h => anterior_of_ancestor h atX))
  have second := right.to_colliderWalk atX atY (fun _ path =>
    path.elim (fun h => anterior_of_ancestor h atX) (fun h => anterior_of_ancestor h atY))
  exact (G.collider_augmented_iff _ _ _).mpr ⟨different, a, b, .join first second⟩

private theorem ancestor_trans {G : MixedGraph n} {u v w : Fin n}
    (first : IsAncestor G u v) (second : IsAncestor G v w) : IsAncestor G u w := by
  induction first with
  | @conditioned u h =>
    have same : u = v := by simpa using h
    exact same.symm ▸ second
  | parent edge _ ih => exact .parent edge ih

/-- Rule 11's graph step. On the directed subgraph induced by the
candidate targets, a unique source reaches every candidate, including
the transit witness. Definite directed arrows are sufficient. -/
theorem rule_eleven_unique_source_ancestor {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) {x y : Fin n} {candidates : Fin n → Prop}
    (predecessor : ∀ v, candidates v → v ≠ x →
      ∃ u, candidates u ∧ G.edge u false v true = true)
    (transit : ∃ t, candidates t ∧ IsAncestor G t y) :
    IsAncestor G x y := by
  have reaches : ∀ r v, rank v = r → candidates v → IsAncestor G x v := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro v atRank member
      by_cases same : v = x
      · subst v
        exact .conditioned (by simp)
      · obtain ⟨u, memberU, edge⟩ := predecessor v member same
        have decreases : rank u < r := atRank ▸ strict _ _ edge
        exact ancestor_trans (ih _ decreases u rfl memberU) (.parent edge (.conditioned (by simp)))
  obtain ⟨t, candidate, toY⟩ := transit
  exact ancestor_trans (reaches _ _ rfl candidate) toY

/-- An augmented I-MAG with the single nonempty soft target {Z}.
Vertices are F, X, Y, Z. The latent parent of X and Y gives X↔Y. -/
def printedR0Example : MixedGraph 4 :=
  ofArcs [(0, 3), (3, 2)] [(1, 2)]

/-- Algorithm 8's R0 premise holds, including an empty separator.
The actual X endpoint on X–Y is a head, so replacing it with the
tail in the printed X→Y←Z discards this I-MAG. -/
theorem printed_r0_changes_outer_head :
    Indicator printedR0Example 0 (vertices [3]) ∧
    printedR0Example.mSeparated (· == 1) (· == 3) (fun _ => false) = true ∧
    oracleAdjacent printedR0Example 1 3 = false ∧
    (List.finRange 4).all (fun u => (List.finRange 4).all fun v =>
      oracleAdjacent printedR0Example u v ==
        (printedR0Example.edge u true v true || printedR0Example.edge u false v true ||
          printedR0Example.edge u true v false)) = true ∧
    printedR0Example.edge 1 true 2 true = true ∧
    printedR0Example.edge 3 false 2 true = true ∧
    printedR0Example.edge 1 false 2 true = false := by
  refine ⟨?_, by cbv, by cbv, by cbv, by decide, by decide, by decide⟩
  unfold Indicator
  decide +kernel

end
end OpenCausalScience.Papers.ZhouKocaoglu2026.OrientationAudit
