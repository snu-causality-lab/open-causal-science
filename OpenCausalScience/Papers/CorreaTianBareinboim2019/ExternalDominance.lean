module
public import OpenCausalScience.Papers.CorreaTianBareinboim2019.GraphCases

/-! # An adjustment pair when IDSB exhausts its recursion

Correa, Tian and Bareinboim (2019), Theorem 5 and R-38, Appendix D,
Lemma 12. Extend the selected-only example by C → Y and C → S.
This finite replay checks the graph decisions of Algorithms 2 and 3.
Source: https://causalai.net/r38.pdf
-/

namespace OpenCausalScience.Papers.CorreaTianBareinboim2019.ExternalDominance

open GraphCases (diagram vertices)
open HybridDistrict (eligible extendedPopulation)
open TianPearl2003.IdentifyRecurrence (ancestors district)
open CorreaTianBareinboim2018.Criterion (Query valid)

@[expose] public section

abbrev w : Fin 7 := 0
abbrev x : Fin 7 := 1
abbrev y : Fin 7 := 2
abbrev a : Fin 7 := 3
abbrev b : Fin 7 := 4
abbrev s : Fin 7 := 5
abbrev c : Fin 7 := 6

def graph := diagram [(w,x), (x,y), (a,s), (b,s), (c,y), (c,s)] [(w,y), (w,a), (x,b)]

def query : Query 7 where
  x := vertices [x]
  y := vertices [y]
  s := s
  x_outside_y := by decide +kernel
  s_outside_x := by decide +kernel
  s_outside_y := by decide +kernel

theorem adjustment_uses_external_margin :
    valid graph query (vertices [w,a,c]) (vertices [c]) (vertices [c]) = true := by cbv

def full : List (Fin 7) := List.finRange 7

theorem idsb_ancestry_and_margin :
    ancestors graph full [y,s] = full ∧
      ancestors graph (full.erase x) [y] = [y,c] ∧
      full.filter (extendedPopulation graph (vertices full) (vertices [c]) s) = [c] := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

def closedParents (current target : List (Fin 7)) : List (Fin 7) :=
  current.filter fun u => target.contains u || target.any (fun v => graph.edge u false v true)

theorem y_requires_rce :
    district graph [y,c] y = [y] ∧
      closedParents full [y] = [x,y,c] ∧
      (closedParents full [y]).filter (· != c) = [x,y] := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

def restricted (current : List (Fin 7)) : MixedGraph 7 where
  edge u m v n := current.contains u && current.contains v && graph.edge u m v n
  symmetric u m v n := by
    rw [graph.symmetric u m v n, Bool.and_comm (current.contains u) (current.contains v)]
  loop_free u m n := by simp [graph.loop_free]
  no_arrow_of_undirected := by
    intro u v w mark line
    simp [graph.no_arrow_of_undirected (Bool.and_eq_true_iff.mp line).2]

/-- The only external variable is C. A subcall that drops it has no
retained population input. -/
def available (current : List (Fin 7)) : Fin 7 → Bool :=
  extendedPopulation (restricted current) (vertices current)
    (vertices (current.filter (· == c))) s

def sourcesForDistricts (current : List (Fin 7)) : List (List (Fin 7)) :=
  let selectionAncestors := vertices (ancestors graph current (district graph current s))
  let components := (current.map (district graph current)).eraseDups
  components.filter (eligible (restricted current) (vertices current)
    selectionAncestors (available current))

/-- The proper ancestral restrictions in RCE line 4, including the
selection-district branch if it is considered among the candidates. -/
def smallerCalls (current target : List (Fin 7)) : List (List (Fin 7) × List (Fin 7)) :=
  ((current.map (district graph current)).eraseDups).filterMap fun component =>
    let restrictedTo := ancestors graph current (component ++ [s])
    if target.all component.contains || restrictedTo.length == current.length then none
    else some (component, restrictedTo)

def h₀ : List (Fin 7) := [w,x,y,a,b,s]
def h₁ : List (Fin 7) := [w,x,a,b,s]
def h₂ : List (Fin 7) := [w,a,b,s]
def h₃ : List (Fin 7) := [a,b,s]

theorem rce_removes_c_and_no_other_factors :
    sourcesForDistricts full = [[c]] ∧ full.erase c = h₀ ∧
    sourcesForDistricts h₀ = [] ∧ sourcesForDistricts h₁ = [] ∧
    sourcesForDistricts h₂ = [] ∧ sourcesForDistricts h₃ = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

theorem rce_remaining_calls :
    ancestors graph h₀ [y,s] = h₀ ∧
    smallerCalls h₀ [y] = [([x,b],h₁), ([s],h₃)] ∧
    smallerCalls h₁ [x,b] = [([w,a],h₂), ([s],h₃)] ∧
    smallerCalls h₂ [w,a] = [([b],h₃), ([s],h₃)] ∧
    smallerCalls h₃ [b] = [] ∧ smallerCalls h₃ [s] = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

end
end OpenCausalScience.Papers.CorreaTianBareinboim2019.ExternalDominance
