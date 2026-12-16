module
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.LocalColliders

/-! Sun et al., arXiv:2601.21014v2. Proposition 3.1, Eq. (2), and
the progress condition of Appendix C's printed Algorithm 2.
https://arxiv.org/abs/2601.21014v2 -/

namespace OpenCausalScience.Papers.SunEtAl2026VISTA.Integration

open MixedGraph
open LiuEtAl2026MILCS.BlanketSeparator (colliderBlanket)
open LiuEtAl2026MILCS.LocalColliders (blanketRegion)

@[expose] public section

variable {n : Nat}

def localEdge (G : MixedGraph n) (focus x : Fin n) (a : Bool) (y : Fin n) (b : Bool) : Bool :=
  blanketRegion G focus x && blanketRegion G focus y && G.edge x a y b

/-- Proposition 3.1 for the graphical blanket. Each edge belongs to
both true endpoint-induced subgraphs. -/
theorem edge_in_both_endpoint_subgraphs {G : MixedGraph n} {x y : Fin n} {a b : Bool}
    (edge : G.edge x a y b = true) :
    localEdge G x x a y b = true ∧ localEdge G y x a y b = true := by
  have different : x ≠ y := by
    rintro rfl
    rw [G.loop_free] at edge
    contradiction
  have walk : G.ColliderWalk (fun _ => true) (x, a) (y, b) := .single rfl rfl edge
  have xy : colliderBlanket G x y = true :=
    (G.collider_augmented_iff _ _ _).mpr ⟨different, a, b, walk⟩
  have yx : colliderBlanket G y x = true :=
    (G.collider_augmented_iff _ _ _).mpr ⟨different.symm, b, a, walk.reverse⟩
  simp [localEdge, blanketRegion, edge, xy, yx]

/-- Cross-multiplied Eq. (2) for positive occurrence. T and C are the
threshold and confidence in common units. -/
def keepsDirection (T C votes reverseVotes : Nat) : Prop :=
  T * (votes + reverseVotes) ≤ C * votes

theorem two_directions_require_half_confidence {T C forward backward : Nat}
    (positive : 0 < forward + backward)
    (ab : keepsDirection T C forward backward) (ba : keepsDirection T C backward forward) :
    T + T ≤ C := by
  unfold keepsDirection at ab ba
  rw [Nat.add_comm backward forward] at ba
  have bound : (T + T) * (forward + backward) ≤ C * (forward + backward) := by
    rw [Nat.add_mul]
    have combined := Nat.add_le_add ab ba
    rwa [← Nat.mul_add C forward backward] at combined
  by_cases order : T + T ≤ C
  · exact order
  · have tooLarge : C < T + T := by omega
    have opposite := Nat.mul_lt_mul_of_pos_right tooLarge positive
    omega

theorem tied_directions_iff_half_confidence {T C votes : Nat} (positive : 0 < votes) :
    keepsDirection T C votes votes ↔ T + T ≤ C := by
  constructor
  · intro good
    exact two_directions_require_half_confidence (by omega) good good
  · intro half
    unfold keepsDirection
    rw [Nat.mul_add, ← Nat.add_mul]
    exact Nat.mul_le_mul_right votes half

/-- Line 4 of the printed FAS loop can take a step exactly when a
source or a sink exists in the current graph. -/
def sourceOrSink {n : Nat} (edge : Fin n → Fin n → Bool) (x : Fin n) : Bool :=
  (List.finRange n).all (fun v => !(edge v x)) ||
    (List.finRange n).all (fun v => !(edge x v))

def directedTriangle (x y : Fin 3) : Bool :=
  ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × Fin 3)).contains (x, y)

/-- This nonempty input to the printed loop has no successful guard.
The prose specifies a largest-imbalance case for exactly such inputs. -/
theorem directed_triangle_has_no_source_or_sink :
    (List.finRange 3).any (sourceOrSink directedTriangle) = false := by decide

end
end OpenCausalScience.Papers.SunEtAl2026VISTA.Integration
