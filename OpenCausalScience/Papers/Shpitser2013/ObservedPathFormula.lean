module
public import OpenCausalScience.Papers.ShpitserTchetgenTchetgen2016.PathReduction
public import OpenCausalScience.Probability.FiniteSummation

/-! Path-specific response masses in a fully observed DAG, with
independent finite vertex noises. The compatibility hypothesis is
checked on the directed suffixes into each queried outcome. -/

namespace OpenCausalScience.Papers.Shpitser2013.ObservedPathFormula

open ShpitserTchetgenTchetgen2016.EdgeGFormula
open ShpitserTchetgenTchetgen2016.PathReduction
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {Ω : Type}

/-- Complete the path response at the outcomes with edge-intervened
responses elsewhere. Marginalizing this row over the other coordinates
uses the joint response on the specified outcomes. -/
def pathRow (m : Model n Ω) (unit : Fin n → Ω) (paths : PathSetting n)
    (edges : EdgeSetting n) (outcomes : Fin n → Bool) : Assignment n :=
  fun v => if outcomes v then pathResponse m.graph m.mechanism unit paths v []
    else evaluate m.graph m.mechanism unit edges v

def pathRowMass (m : Model n Ω) (unit : Fin n → Ω) (paths : PathSetting n)
    (edges : EdgeSetting n) (outcomes : Fin n → Bool) (row : Assignment n) : Rat :=
  integrate m (List.finRange n) unit fun u =>
    indicator ((List.finRange n).all fun v => pathRow m u paths edges outcomes v == row v)

theorem path_row_eq_edge_row (m : Model n Ω) (unit : Fin n → Ω) (paths : PathSetting n)
    (edges : EdgeSetting n) (outcomes : Fin n → Bool)
    (compatible : ∀ v, outcomes v = true → Compatible m.graph paths edges v) :
    pathRow m unit paths edges outcomes = evaluate m.graph m.mechanism unit edges := by
  funext v
  cases query : outcomes v
  · simp [pathRow, query]
  · simp only [pathRow, query, ite_true]
    exact path_response_eq_edge_response m.graph m.mechanism unit paths edges v (compatible v query)

theorem path_row_mass_eq_product (m : Model n Ω) (unit : Fin n → Ω) (paths : PathSetting n)
    (edges : EdgeSetting n) (outcomes : Fin n → Bool)
    (compatible : ∀ v, outcomes v = true → Compatible m.graph paths edges v) (row : Assignment n)
    (supported : ∀ v, observedParentMass m unit v (parents m.graph edges row v) ≠ 0) :
    pathRowMass m unit paths edges outcomes row =
      productOver (List.finRange n) (fun v => observedConditional m unit v
        (parents m.graph edges row v) (row v)) := by
  have masses : pathRowMass m unit paths edges outcomes row = jointMass m unit edges row := by
    simp only [pathRowMass, jointMass, path_row_eq_edge_row m _ paths edges outcomes compatible]
  rw [masses, edge_g_formula m unit edges row supported]
  unfold productOver
  rw [List.prod_eq_foldr, List.foldr_map]

/-- Sum the supported full rows extending a queried outcome assignment.
The equality holds for any finite list of these rows. -/
theorem path_marginal_eq_observed_formula (m : Model n Ω) (unit : Fin n → Ω)
    (paths : PathSetting n) (edges : EdgeSetting n) (outcomes : Fin n → Bool)
    (compatible : ∀ v, outcomes v = true → Compatible m.graph paths edges v)
    (rows : List (Assignment n))
    (supported : ∀ row ∈ rows, ∀ v, observedParentMass m unit v (parents m.graph edges row v) ≠ 0) :
    sumOver rows (pathRowMass m unit paths edges outcomes) =
      sumOver rows (fun row => productOver (List.finRange n) (fun v =>
        observedConditional m unit v (parents m.graph edges row v) (row v))) :=
  sum_congr _ _ _ fun row member =>
    path_row_mass_eq_product m unit paths edges outcomes compatible row (supported row member)

end
end OpenCausalScience.Papers.Shpitser2013.ObservedPathFormula
