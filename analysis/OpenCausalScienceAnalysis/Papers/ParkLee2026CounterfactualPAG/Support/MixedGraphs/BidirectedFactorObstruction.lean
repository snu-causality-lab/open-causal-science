import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BidirectedPairLabels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DerivativeVariableSupport

/-! A factorization into disjoint argument supports cannot separate a
bidirected edge when each specialized factor uses the corresponding mean. -/

namespace CtfLean.BidirectedFactorObstruction

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap
open BlockMomentDerivatives BidirectedPairLabels DerivativeVariableSupport
open ResponseEventPolynomials ZeroSpecializationDegrees MvPolynomial

variable {V : Type} [DecidableEq V] [Fintype V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

private abbrev Coordinate (reference : Valuation Value) (bidirected : V → V → Prop) :=
  Label (Connected bidirected) (Basis (graph := graph) reference)

omit [DecidableEq V] [Fintype V]
  [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem separated_scopes
    (reference : Valuation Value) (bidirected : V → V → Prop)
    (left right : Finset V) (apart : Disjoint left right)
    {v w : V} (inLeft : v ∈ left) (inRight : w ∈ right)
    (pair vKey wKey : Coordinate (graph := graph) reference bidirected)
    (vSingle : v ∈ vertices vKey) (wSingle : w ∈ vertices wKey)
    (vPair : v ∈ vertices pair) (wPair : w ∈ vertices pair)
    (p q : MvPolynomial (Coordinate (graph := graph) reference bidirected) ℝ)
    (leftScope : ∀ label ∈ p.vars, vertices label ⊆ left)
    (rightScope : ∀ label ∈ q.vars, vertices label ⊆ right)
    (vDerivative : pderiv vKey (meanSpecialize p) ≠ 0)
    (wDerivative : pderiv wKey (meanSpecialize q) ≠ 0)
    (identity : meanSpecialize (pderiv pair (p * q)) =
      pderiv wKey (pderiv vKey (meanSpecialize (p * q)))) :
    False := by
  have vNotRight : v ∉ right := Finset.disjoint_left.mp apart inLeft
  have wNotLeft : w ∉ left := fun bw => Finset.disjoint_left.mp apart bw inRight
  have absentLeft : vKey ∉ q.vars := fun used => vNotRight (rightScope vKey used vSingle)
  have absentRight : wKey ∉ p.vars := fun used => wNotLeft (leftScope wKey used wSingle)
  let keep (key : Coordinate (graph := graph) reference bidirected) : Prop :=
    key.1.val.card = 1
  have usage : pair ∈ p.vars ∨ pair ∈ q.vars :=
    paired_derivative_forces_usage (I := Coordinate (graph := graph) reference bidirected)
      (K := ℝ) keep pair vKey wKey p q absentRight absentLeft vDerivative wDerivative identity
  exact usage.elim (fun used => wNotLeft (leftScope pair used wPair))
    (fun used => vNotRight (rightScope pair used vPair))

theorem factorization_cannot_split_interaction (reference : Valuation Value)
    (bidirected : V → V → Prop) (event : ResponseState Value graph → Prop)
    (left right : Finset V) (apart : Disjoint left right)
    {v w : V} (inLeft : v ∈ left) (inRight : w ∈ right) (edge : bidirected v w)
    (vIndex : Basis (graph := graph) reference v) (wIndex : Basis (graph := graph) reference w)
    (p q : MvPolynomial (Coordinate (graph := graph) reference bidirected) ℝ)
    (factors : eventPolynomial reference bidirected event = p * q)
    (leftScope : ∀ label ∈ p.vars, vertices label ⊆ left)
    (rightScope : ∀ label ∈ q.vars, vertices label ⊆ right)
    (vDerivative : pderiv (vertexKey bidirected v vIndex) (meanSpecialize p) ≠ 0)
    (wDerivative : pderiv (vertexKey bidirected w wIndex) (meanSpecialize q) ≠ 0) :
    False := by
  have different : v ≠ w := by
    intro equal
    subst w
    exact Finset.disjoint_left.mp apart inLeft inRight
  let pair : Coordinate (graph := graph) reference bidirected :=
    edgeKey bidirected different edge vIndex wIndex
  let vKey : Coordinate (graph := graph) reference bidirected := vertexKey bidirected v vIndex
  let wKey : Coordinate (graph := graph) reference bidirected := vertexKey bidirected w wIndex
  have vSingle : v ∈ vertices vKey := Finset.mem_singleton_self v
  have wSingle : w ∈ vertices wKey := Finset.mem_singleton_self w
  have vPair : v ∈ vertices pair := by
    change v ∈ insert v ({w} : Finset V)
    exact Finset.mem_insert_self v {w}
  have wPair : w ∈ vertices pair := by
    change w ∈ insert v ({w} : Finset V)
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have identity := event_edge_derivative (graph := graph) bidirected reference event
    different edge vIndex wIndex
  rw [factors] at identity
  exact separated_scopes (graph := graph) reference bidirected left right apart inLeft inRight
    pair vKey wKey vSingle wSingle vPair wPair p q leftScope rightScope
    vDerivative wDerivative identity

#print axioms factorization_cannot_split_interaction

end CtfLean.BidirectedFactorObstruction
