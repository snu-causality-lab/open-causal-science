import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PairInteractionDerivative

/-! Every bidirected edge carries the paired coordinate matching any
specified local basis indices at its two endpoints. -/

namespace CtfLean.BidirectedPairLabels

open CompleteMomentLabels CombinatorialCumulants PairInteractionDerivative ControlledTau

variable {V : Type} [DecidableEq V] {Old : V → Type}
variable (bidirected : V → V → Prop)

theorem edge_connected {v w : V} (different : v ≠ w) (edge : bidirected v w) :
    Connected bidirected ({v, w} : Finset V) := by
  let e : InducedEdge bidirected ({v, w} : Finset V) :=
    ⟨(v, w), by simp, by simp, different, edge⟩
  refine ⟨⟨v, by simp⟩, ?_⟩
  intro a b inA inB
  have atA : a = v ∨ a = w := by simpa only [Finset.mem_insert, Finset.mem_singleton] using inA
  have atB : b = v ∨ b = w := by simpa only [Finset.mem_insert, Finset.mem_singleton] using inB
  rcases atA with rfl | rfl <;> rcases atB with rfl | rfl
  · exact .stay
  · exact .forward e .stay
  · exact .backward e .stay
  · exact .stay

def vertexKey (v : V) (index : Old v) : Label (Connected bidirected) Old :=
  ⟨⟨{v}, singleton_connected bidirected v⟩, fun s =>
    (Finset.mem_singleton.mp s.property).symm ▸ index⟩

def edgeKey {v w : V} (different : v ≠ w) (edge : bidirected v w)
    (left : Old v) (right : Old w) : Label (Connected bidirected) Old :=
  ⟨⟨{v, w}, edge_connected bidirected different edge⟩, fun s =>
    if same : s.val = v then same.symm ▸ left else
      let possibilities : s.val = v ∨ s.val = w := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using s.property
      (possibilities.resolve_left same).symm ▸ right⟩

theorem edgeKey_left {v w : V} (different : v ≠ w) (edge : bidirected v w)
    (left : Old v) (right : Old w) :
    singletonKey (singleton_connected bidirected) (edgeKey bidirected different edge left right)
      ⟨v, by simp [edgeKey]⟩ = vertexKey bidirected v left := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext site
    obtain ⟨x, hx⟩ := site
    have same : x = v := Finset.mem_singleton.mp hx
    subst x
    simp [singletonKey, edgeKey, vertexKey, restrictIndices]

theorem edgeKey_right {v w : V} (different : v ≠ w) (edge : bidirected v w)
    (left : Old v) (right : Old w) :
    singletonKey (singleton_connected bidirected) (edgeKey bidirected different edge left right)
      ⟨w, by simp [edgeKey]⟩ = vertexKey bidirected w right := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext site
    obtain ⟨x, hx⟩ := site
    have same : x = w := Finset.mem_singleton.mp hx
    subst x
    simp [singletonKey, edgeKey, vertexKey, restrictIndices, different.symm]

section ResponseEvents

open WorldTerms FiniteExogenous ControlledCumulantMap
open ResponseEventPolynomials BlockMomentDerivatives MvPolynomial

variable [Fintype V] {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

theorem event_edge_derivative (reference : Valuation Value)
    (event : ResponseState Value graph → Prop) {v w : V}
    (different : v ≠ w) (edge : bidirected v w)
    (left : Basis (graph := graph) reference v) (right : Basis (graph := graph) reference w) :
    meanSpecialize
      (pderiv (edgeKey bidirected different edge left right) (eventPolynomial reference bidirected event)) =
      pderiv (vertexKey bidirected w right)
        (pderiv (vertexKey bidirected v left) (meanSpecialize (eventPolynomial reference bidirected event))) := by
  let pair := edgeKey bidirected different edge left right
  have paired := paired_event_derivative_eq_singletons reference bidirected event pair
    ⟨v, by simp [pair, edgeKey]⟩ ⟨w, by simp [pair, edgeKey]⟩ different rfl
  simpa only [pair, edgeKey_left, edgeKey_right] using paired

end ResponseEvents

#print axioms edge_connected
#print axioms edgeKey_left
#print axioms edgeKey_right
#print axioms event_edge_derivative

end CtfLean.BidirectedPairLabels
