module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.IntegratedR1

/-! # A cross-regime failure of the printed OrientG rule

Liu et al., arXiv:2612.10686v1, Appendix G, Algorithm 3.
The focal vertex is B. The edge into B and the separator {B} come from
do(H), and the B–G adjacency comes from do(A). The integrated triple
meets the printed rule; G and B are joined in the original graph only by
inducing paths with an arrowhead at B.
https://arxiv.org/pdf/2612.10686v1#page=35 -/

namespace OpenCausalScience.Papers.LiuEtAl2026MILCS.OrientGExample

open MixedGraph BlanketSeparator LocalColliders InducingWitnesses
open InterventionProjection (cutHeads)
open HauserBuhlmann2012.InterventionalEquivalence (Conservative)

@[expose] public section

abbrev u : Fin 9 := 0
abbrev a : Fin 9 := 1
abbrev b : Fin 9 := 2
abbrev k : Fin 9 := 3
abbrev l : Fin 9 := 4
abbrev h : Fin 9 := 5
abbrev m : Fin 9 := 6
abbrev n : Fin 9 := 7
abbrev g : Fin 9 := 8

/-- The bidirected edges can be realized by five independent latent roots. -/
def original : MixedGraph 9 := ofArcs
  [(b, m), (b, n), (m, g), (n, g), (k, h), (l, h), (h, g)]
  [(u, a), (a, b), (b, k), (k, l), (l, g)]

def afterH : MixedGraph 9 := cutHeads original (· == h)
def afterA : MixedGraph 9 := cutHeads original (· == a)

theorem conservative_regimes : Conservative [(· == h), (· == a)] := by
  intro v
  by_cases same : v = h
  · exact ⟨(· == a), by simp, by subst v; decide⟩
  · exact ⟨(· == h), by simp, by simp [same]⟩

theorem original_ranked :
    RankStrict original Fin.val ∧ ∀ x y, original.edge x false y false = false := by
  decide +kernel

/-- The first learner has the whole observed set in its B-blanket.
The latter learner excludes only the isolated pair A,U. -/
theorem local_regions :
    (List.finRange 9).all (blanketRegion afterH b) = true ∧
    (List.finRange 9).all (fun v => blanketRegion afterA b v == (v != a && v != u)) = true := by
  exact ⟨by cbv, by cbv⟩

/-- The increasing-size oracle search must first find {B}, independent
of the internal order of the sets of size one. -/
theorem unique_singleton_separator_in_first_regime :
    afterH.mSeparated (· == a) (· == g) (fun _ => false) = false ∧
    (List.finRange 9).all (fun v => (v == a) || (v == g) ||
      (afterH.mSeparated (· == a) (· == g) (· == v) == (v == b))) = true := by
  exact ⟨by cbv, by cbv⟩

/-- The exact oracle skeleton and the unshielded colliders used in
the first focal extraction. The R1 extensions B→M and B→N use the
absence of A–M and A–N and the noncollider at B on each triple. -/
theorem first_regime_skeleton_and_colliders :
    (List.finRange 9).filter (oracleAdjacent afterH b) = [a, k, m, n] ∧
    oracleAdjacent afterH u a = true ∧ oracleAdjacent afterH k l = true ∧
    oracleAdjacent afterH a k = false ∧ oracleAdjacent afterH u b = false ∧
    oracleAdjacent afterH b l = false ∧
    oracleAdjacent afterH a m = false ∧ oracleAdjacent afterH a n = false ∧
    afterH.mSeparated (· == a) (· == k) (fun _ => false) = true ∧
    afterH.mSeparated (· == u) (· == b) (fun _ => false) = true ∧
    afterH.mSeparated (· == b) (· == l) (fun _ => false) = true ∧
    afterH.mSeparated (· == a) (· == m) (· == b) = true ∧
    afterH.mSeparated (· == a) (· == n) (· == b) = true := by
  repeat first | apply And.intro | cbv

/-- G is neither a B-neighbor nor part of a B-containing unshielded
collider in the first regime. The only possible middles of B–V–G
are M and N, and the two corresponding directed chains are noncolliders. -/
theorem no_g_edge_extracted_in_first_regime :
    oracleAdjacent afterH b g = false ∧
    ((List.finRange 9).filter (fun v =>
      oracleAdjacent afterH b v && oracleAdjacent afterH v g)) = [m, n] ∧
    afterH.edge b false m true = true ∧ afterH.edge m false g true = true ∧
    afterH.edge b false n true = true ∧ afterH.edge n false g true = true := by
  repeat first | apply And.intro | cbv

/-- The second regime retains B–G. It gives no unshielded premise for
orienting a tail at B on B–G. B→G←H is unshielded in the regime MAG,
since B and H are nonadjacent and both are ancestors of G. -/
theorem second_regime_focal_skeleton :
    (List.finRange 9).filter (oracleAdjacent afterA b) = [k, m, n, g] ∧
    (List.finRange 9).all (fun v => !oracleAdjacent afterA b v || (v == g) ||
      oracleAdjacent afterA v g) = true ∧
    (List.finRange 9).all (fun v => !oracleAdjacent afterA a v) = true ∧
    oracleAdjacent afterA b h = false ∧ oracleAdjacent afterA h g = true ∧
    (afterA.ancestorVertices (· == g)).contains b = true ∧
    (afterA.ancestorVertices (· == g)).contains h = true := by
  repeat first | apply And.intro | cbv

/-- The retained B–G edge has a raw inducing witness in the original graph. -/
theorem original_bidirected_inducing_path : InducingPath original b true g true := by
  have hToG : IsAncestor original h g := .parent (v := g) (by decide) (.conditioned (by decide))
  have kToG : IsAncestor original k g := .parent (by decide) hToG
  have lToG : IsAncestor original l g := .parent (by decide) hToG
  exact ⟨[k, l], .cons (by decide) (.inr kToG)
    (.cons (by decide) (.inr lToG) (.edge (by decide))), by decide⟩

private theorem first_hop_away_from_g (first : Arrival 9)
    (edge : original.edge b false first.1 first.2 = true) : first.1 ≠ g := by
  rintro same
  rw [same] at edge
  have absent (mark : Bool) : original.edge b false g mark = false := by
    cases mark <;> decide
  rw [absent] at edge
  contradiction

private theorem second_hop_back_to_b (first next : Arrival 9)
    (initial : original.edge b false first.1 first.2 = true)
    (step : original.ColliderStep (fun _ => true) first next) : next = (b, false) := by
  have exhaustive : ∀ (v w : Fin 9) (p q : Bool),
      original.edge b false v p = true → original.edge v true w q = true →
      w = b ∧ q = false := by decide +kernel
  obtain ⟨v, p⟩ := first
  obtain ⟨w, q⟩ := next
  obtain ⟨rfl, rfl⟩ := exhaustive v w p q initial step.2.2
  rfl

/-- The rule's output B→G has no matching inducing path. A tail at B
can start only via M or N. To make either a collider, the walk must
return to B with a tail and then cannot continue through B. -/
theorem oriented_tail_has_no_original_witness {mark : Bool} :
    ¬ InducingPath original b false g mark := by
  intro witness
  have path : original.ColliderWalk (fun _ => true) (b, false) (g, mark) :=
    witness.to_colliderWalk rfl rfl (fun _ _ => rfl)
  obtain ⟨first, _, firstEdge, reaches⟩ := path.first_edge
  have atFirstOrB {last : Arrival 9}
      (route : Reach (original.ColliderStep (fun _ => true)) first last) :
      last = first ∨ last = (b, false) := by
    induction route with
    | refl => exact .inl rfl
    | extend _ step ih =>
      rcases ih with atFirst | atB
      · rw [atFirst] at step
        exact .inr (second_hop_back_to_b _ _ firstEdge step)
      · rw [atB] at step
        exact (Bool.false_ne_true step.1).elim
  rcases atFirstOrB reaches with equal | back
  · exact first_hop_away_from_g first firstEdge (congrArg Prod.fst equal).symm
  · exact (by decide : g ≠ b) (congrArg Prod.fst back)


/-- Raw paths for the two regime adjacencies used by the integrated rule.
The inducing path in do(A) enters B even though B is an ancestor of G. -/
theorem regime_inducing_paths :
    InducingPath afterH a true b true ∧ InducingPath afterA b true g true := by
  have hToG : IsAncestor afterA h g := .parent (v := g) (by decide) (.conditioned (by decide))
  have kToG : IsAncestor afterA k g := .parent (by decide) hToG
  have lToG : IsAncestor afterA l g := .parent (by decide) hToG
  exact ⟨⟨[], .edge (by decide), by decide⟩,
    ⟨[k, l], .cons (by decide) (.inr kToG)
      (.cons (by decide) (.inr lToG) (.edge (by decide))), by decide⟩⟩

/-- Separation and adjacency premises of the cross-regime use of
Appendix G. The adjacency on the right is absent in the separating
regime; inducing adjacency is strictly weaker than an original edge. -/
theorem cross_regime_data :
    ¬ afterH.WalkConnected (· == a) (· == g) (· == b) ∧
    oracleAdjacent afterH a b = true ∧ oracleAdjacent afterH b g = false ∧
    oracleAdjacent afterA a g = false ∧ oracleAdjacent afterA b g = true ∧
    (∀ p q, original.edge b p g q = false) := by
  refine ⟨(afterH.m_separated_iff_no_walk _ _ _).mp (by cbv),
    by cbv, no_g_edge_extracted_in_first_regime.1, by cbv, by cbv, ?_⟩
  decide

/-- Algorithm 3 can use a separating regime with the head at B and a
different regime for the B–G adjacency. Its proposed raw marked
output cannot be realized by either permitted witness in the original. -/
theorem printed_orientation_has_no_witness :
    ¬ (original.edge b false g true = true ∨ InducingPath original b false g true) := by
  rintro (edge | path)
  · exact Bool.false_ne_true ((cross_regime_data.2.2.2.2.2 false true).symm.trans edge)
  · exact oriented_tail_has_no_original_witness path

end

end OpenCausalScience.Papers.LiuEtAl2026MILCS.OrientGExample
