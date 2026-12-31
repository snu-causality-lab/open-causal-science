module
public import OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
public import OpenCausalScience.Graph.DSeparation

/-! # Separating sets for known gaps in PC-BK

Schubert, Aslanidis, Claassen and Magliacane (2026), Algorithms 2–3.
Given the actual parents among the retained candidates, the second pass
can find a separator. Its membership of the middle vertex is exactly the
information needed to distinguish a collider from a noncollider.

Source: https://matyasch.github.io/bk/
-/

namespace OpenCausalScience.Papers.SchubertEtAl2026BK.KnownGaps

open VermaPearl1990.DAGEquivalence
open KimEtAl2026.BayesBallCorrectness

@[expose] public section

variable {n : Nat}

/-- The candidate space in the gap pass contains a separating parent set
when it contains every true parent of both endpoints. -/
theorem gap_has_candidate_separator {G : DAG n} {x y : Fin n}
    (distinct : x ≠ y) (gap : ¬ Adjacent G x y) (candidates : Fin n → Fin n → Bool)
    (keepsParents : ∀ u p, G.edge p u = true → candidates u p = true) :
    (∃ Z : Conditioning G, (∀ v, Z.member v = true → candidates x v = true) ∧
      ¬ DConnected Z x y) ∨
    (∃ Z : Conditioning G, (∀ v, Z.member v = true → candidates y v = true) ∧
      ¬ DConnected Z y x) := by
  rcases nonadjacent_has_separator distinct gap with left | right
  · exact .inl ⟨parentCondition G x, keepsParents x, left⟩
  · exact .inr ⟨parentCondition G y, keepsParents y, right⟩

theorem gap_separator_marks_unshielded_collider {G : DAG n} {x middle y : Fin n}
    (Z : Conditioning G) (left : Adjacent G x middle) (right : Adjacent G y middle)
    (distinct : x ≠ y) (outsideX : Z.member x = false) (outsideY : Z.member y = false)
    (separated : ¬ DConnected Z x y) :
    Z.member middle = false ↔ HeadToHead G x middle y :=
  middle_omitted_iff_headToHead_of_separating Z left right distinct outsideX outsideY separated

/-- Figure 1's ordered labels are X, V, Y. -/
def chain : DAG 3 where
  edge a b := (a == 0 && b == 1) || (a == 1 && b == 2)
  rank := Fin.val
  edge_increases := by decide

/-- Using the empty set in place of the missing sepset gives the wrong
answer on the Figure 1 chain. -/
theorem figure_one_gap_needs_middle :
    chain.dSeparated 0 2 [] = some false ∧
    chain.dSeparated 0 2 [1] = some true ∧
    ¬ HeadToHead chain 0 1 2 := by
  exact ⟨by cbv, by cbv, fun arrows => by
    have wrong : chain.edge 2 1 = false := rfl
    exact Bool.noConfusion (wrong.symm.trans arrows.2)⟩

end
end OpenCausalScience.Papers.SchubertEtAl2026BK.KnownGaps
