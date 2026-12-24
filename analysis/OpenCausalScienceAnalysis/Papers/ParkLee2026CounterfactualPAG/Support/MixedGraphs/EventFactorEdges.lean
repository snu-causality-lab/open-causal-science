import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ResponseEventRelevance
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeanSupportWitness
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BidirectedFactorObstruction
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ReducedRatio

/-! A factorization of an actual event polynomial cannot place the
endpoints of a bidirected edge in different argument supports. -/

namespace CtfLean.EventFactorEdges

open WorldTerms FiniteExogenous CompleteMomentLabels
open ResponseEventPolynomials ResponseEventRelevance WeightedPolynomialDegrees
open BlockMomentDerivatives MeanSupportWitness BidirectedFactorObstruction ReducedRatio
open MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable [∀ v, Fintype (Value v)]
variable (reference : Valuation Value) (bidirected : V → V → Prop)

private abbrev Coordinate (reference : Valuation Value) (bidirected : V → V → Prop) :=
  Label (Connected bidirected) (ControlledCumulantMap.Basis (graph := graph) reference)

theorem no_edge_between_factor_scopes
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) (nonempty : ∃ tables, event tables)
    {p q : MvPolynomial (Coordinate (graph := graph) reference bidirected) ℝ}
    (factors : eventPolynomial reference bidirected event = p * q)
    (left right : Finset V) (apart : Disjoint left right)
    (leftScope : ∀ i ∈ p.vars, vertices i ⊆ left)
    (rightScope : ∀ i ∈ q.vars, vertices i ⊆ right)
    {v w : V} (inLeft : v ∈ left) (inRight : w ∈ right)
    (vUsed : 0 < p.weightedTotalDegree (argumentWeight vertices v))
    (wUsed : 0 < q.weightedTotalDegree (argumentWeight vertices w)) :
    ¬ bidirected v w := by
  intro edge
  have vDegree := (factor_degrees_preserved_at_vertex reference bidirected symmetric
    at_least_two event nonempty factors v).1
  have wDegree := (factor_degrees_preserved_at_vertex reference bidirected symmetric
    at_least_two event nonempty factors w).2
  obtain ⟨vIndex, inP⟩ := meanSpecialize_vertexKey_witness bidirected v p
    (vDegree.symm ▸ vUsed)
  obtain ⟨wIndex, inQ⟩ := meanSpecialize_vertexKey_witness bidirected w q
    (wDegree.symm ▸ wUsed)
  exact factorization_cannot_split_interaction (graph := graph) reference bidirected event
    left right apart inLeft inRight edge vIndex wIndex p q factors leftScope rightScope
    (pderiv_ne_zero_of_mem_vars inP) (pderiv_ne_zero_of_mem_vars inQ)

#print axioms no_edge_between_factor_scopes

end CtfLean.EventFactorEdges
