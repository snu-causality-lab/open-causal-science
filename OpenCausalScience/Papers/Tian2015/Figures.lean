module
public import OpenCausalScience.Papers.Tian2015.MGraph

/-! # The m-graphs of Figures 1–3

Tian (AISTATS 2015),
[Figure 1](https://proceedings.mlr.press/v38/tian15.pdf#page=4),
[Figure 2](https://proceedings.mlr.press/v38/tian15.pdf#page=5) and
[Figure 3](https://proceedings.mlr.press/v38/tian15.pdf#page=6).
In Figures 1 and 2, `X` is observed and `Y` partially observed. In Figure 3,
`X` is partially observed. Figures 1(a), 2(a) and 3(a) are G-MAR, and
Figure 3(b), with the arrow `X → R_X`, is not. Section 5 of the paper uses
the last two graphs to show that the independence `X ⊥ R_X` of Figure 3(a)
cannot be tested from the observed data. That claim is not formalized here.
-/

namespace OpenCausalScience.Papers.Tian2015.Figures

open OpenCausalScience MGraph

@[expose] public section

/-- Vertex `0` is `X`, vertex `1` is `Y` and vertex `2` is `R_Y`. -/
def figureRole (v : Fin 3) : Role :=
  if v = 0 then .observed else if v = 1 then .partiallyObserved else .indicator

def figure1a : MGraph 3 where
  graph :=
    { edge := fun u v => ([(0, 1)] : List (Fin 3 × Fin 3)).contains (u, v)
      rank := fun v => v.val
      edge_increases := by decide }
  role := figureRole
  response _ := 2
  response_indicator := by decide
  response_injective := by decide
  indicator_children := by decide

def figure2a : MGraph 3 where
  graph :=
    { edge := fun u v => ([(0, 1), (0, 2)] : List (Fin 3 × Fin 3)).contains (u, v)
      rank := fun v => v.val
      edge_increases := by decide }
  role := figureRole
  response _ := 2
  response_indicator := by decide
  response_injective := by decide
  indicator_children := by decide

theorem figure1a_gmar : figure1a.GMAR := (figure1a.gmarCheck_iff).mp (by decide)

theorem figure2a_gmar : figure2a.GMAR := (figure2a.gmarCheck_iff).mp (by decide)

/-- Vertex `0` is `X` and vertex `1` is `R_X`. -/
def figure3Role (v : Fin 2) : Role := if v = 0 then .partiallyObserved else .indicator

def figure3 (arrow : Bool) : MGraph 2 where
  graph :=
    { edge := fun u v => arrow && u = 0 && v = 1
      rank := fun v => v.val
      edge_increases := by cases arrow <;> decide }
  role := figure3Role
  response _ := 1
  response_indicator := by decide
  response_injective := by decide
  indicator_children := by cases arrow <;> decide

theorem figure3a_gmar : (figure3 false).GMAR := ((figure3 false).gmarCheck_iff).mp (by decide)

theorem figure3b_not_gmar : ¬ (figure3 true).GMAR := by
  rw [← (figure3 true).gmarCheck_iff]
  decide

end

end OpenCausalScience.Papers.Tian2015.Figures
