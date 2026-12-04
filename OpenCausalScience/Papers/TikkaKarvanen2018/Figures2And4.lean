module
public import OpenCausalScience.Papers.TikkaKarvanen2018.GraphPruning
public import OpenCausalScience.Graph.DirectedMixedGraph

/-! # Pruning examples from Tikka and Karvanen (2018), Figures 2 and 4

The Figure 2 candidate set passes the latent-projection check. In Figure 4,
the same candidate calculation succeeds, but omitting W adds X₁ ↔ X₂ to the
latent projection. These are statements about the drawn graphs.
https://www.jmlr.org/papers/v18/17-563.html
-/

namespace OpenCausalScience.Papers.TikkaKarvanen2018.Figures2And4

open GraphPruning
open MixedGraph (ofArcs vertices)

@[expose] public section

namespace Figure2

abbrev w₁ : Fin 5 := 0
abbrev w₂ : Fin 5 := 1
abbrev x : Fin 5 := 2
abbrev z : Fin 5 := 3
abbrev y : Fin 5 := 4

def graph := ofArcs [(w₁,w₂), (w₁,x), (w₂,x), (x,z), (z,y)]
  [(w₁,w₂), (w₁,x), (x,y)]

def treatment := vertices [x]
def outcome := vertices [y]
def retained := retainedAfterCandidates graph treatment outcome

theorem removes_w₁_and_w₂ : candidates graph treatment outcome = [w₁, w₂] := by cbv

theorem projection_equals_induced : ∀ (u v : Fin 5) (a b : Bool),
    projectedEdge graph retained u a v b = inducedEdge graph retained u a v b := by
  unfold retained retainedAfterCandidates
  rw [removes_w₁_and_w₂]
  decide +kernel

end Figure2

namespace Figure4

abbrev w : Fin 5 := 0
abbrev x₁ : Fin 5 := 1
abbrev x₂ : Fin 5 := 2
abbrev z : Fin 5 := 3
abbrev y : Fin 5 := 4

def graph := ofArcs [(w,x₁), (w,x₂), (x₁,z), (z,y), (x₂,y)]
  [(w,x₁), (x₁,y), (x₂,z)]

def treatment := vertices [x₁, x₂]
def outcome := vertices [y]
def retained := retainedAfterCandidates graph treatment outcome

theorem w_is_candidate : candidates graph treatment outcome = [w] := by cbv

/-- The projection draws an additional bidirected edge between the treatments. -/
theorem projection_adds_treatment_confounding :
    projectedEdge graph retained x₁ true x₂ true = true ∧
      inducedEdge graph retained x₁ true x₂ true = false := by
  unfold retained retainedAfterCandidates
  rw [w_is_candidate]
  decide +kernel

theorem projection_differs_exactly_at_treatment_confounding :
    ∀ (u v : Fin 5) (a b : Bool), projectedEdge graph retained u a v b =
      (inducedEdge graph retained u a v b ||
        (a && b && ((u == x₁ && v == x₂) || (u == x₂ && v == x₁)))) := by
  unfold retained retainedAfterCandidates
  rw [w_is_candidate]
  decide +kernel

end Figure4
end
end OpenCausalScience.Papers.TikkaKarvanen2018.Figures2And4
