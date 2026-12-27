module
public import OpenCausalScience.Papers.WienobstEtAl2024.FrontdoorSearch
meta import OpenCausalScience.Papers.WienobstEtAl2024.FrontdoorSearch

/-! # The constrained front-door example in Wienöbst et al. (2024), Figure 2

Source: https://arxiv.org/html/2211.16468v4#S3.F2
-/

namespace OpenCausalScience.Papers.WienobstEtAl2024.Figure2

open FrontdoorSearch

-- Vertex order: U1, U2, U3, D, U4, X, A, B, C, Y.
private def graph : DAG 10 where
  edge u v := decide (u.val < v.val) &&
    [(0, 5), (0, 9), (1, 5), (1, 8), (2, 7), (2, 9), (3, 4), (3, 6),
      (4, 9), (5, 6), (6, 7), (7, 8), (8, 9)].contains (u.val, v.val)
  rank := Fin.val
  edge_increases _ _ present := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at present
    exact present.1

private def verdict (required allowed : List (Fin 10)) : Option (List Nat) :=
  (findFrontdoorSet graph (singleton 5) (singleton 9) (members required)
    (members allowed)).map fun z => ((List.finRange 10).filter z).map Fin.val

#guard verdict [] [3, 6, 7, 8] == some [3, 6]
#guard verdict [3] [3, 6, 7, 8] == some [3, 6]
#guard verdict [7] [3, 6, 7, 8] == none
#guard verdict [] [6, 7, 8] == none

end OpenCausalScience.Papers.WienobstEtAl2024.Figure2
