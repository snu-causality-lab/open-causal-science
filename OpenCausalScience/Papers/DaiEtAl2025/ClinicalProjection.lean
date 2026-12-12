module
public import OpenCausalScience.Graph.DSeparation
public import OpenCausalScience.Graph.MSeparation

/-! # Dai et al. (2025), clinical-trial projections

Figures 3(a,b) give the observational DAG and the interventional twin DAG. Figures
4(a,b) give their projected MAGs. This finite check obtains adjacency from
the legal selected d-separation queries in §3.3.1 and endpoint marks from
ancestry as in Definition 4. It also checks d-separation against m-separation
on each displayed graph for every legal singleton query.

Source: https://proceedings.iclr.cc/paper_files/paper/2025/file/9edce07129d2ec4c511a8783eb3d81b5-Paper-Conference.pdf
-/

namespace OpenCausalScience.Papers.DaiEtAl2025.ClinicalProjection

@[expose] public section

/-- The common vertex order is ζ, X₁, X₂, X₁⋆, ε₁, and the selection node
(S₁ in the baseline, S⋆ under intervention). The baseline adds isolated
ζ, X₁⋆ and ε₁ to Figure 3(a). -/
def twinDag (targetX1 : Bool) : DAG 6 where
  edge u v :=
    if targetX1 then
      match u.val, v.val with
      | 0, 1 | 4, 1 | 4, 3 | 3, 5 | 2, 5 => true
      | _, _ => false
    else
      match u.val, v.val with
      | 1, 5 | 2, 5 => true
      | _, _ => false
  rank v := if v == 5 then 2 else if v == 1 || v == 3 then 1 else 0
  edge_increases := by cases targetX1 <;> decide

def observedVertex (v : Fin 3) : Fin 6 :=
  ⟨v.val, Nat.lt_trans v.isLt (by decide)⟩

def selectedDSeparated (targetX1 : Bool) (u v : Fin 3) (cond : BitVec 3) : Option Bool :=
  let observedConditioned := ((List.finRange 3).filter (MarkedGraph.conditioned cond)).map observedVertex
  (twinDag targetX1).dSeparated (observedVertex u) (observedVertex v) (5 :: observedConditioned)

/-- For distinct observed endpoints there are exactly two legal conditioning
sets: empty and the singleton containing the third observed vertex. -/
def projectedGraph (targetX1 : Bool) : MarkedGraph 3 :=
  MarkedGraph.ofAscending fun u v =>
    let remaining := BitVec.ofNat 3 (7 - 2 ^ u.val - 2 ^ v.val)
    if selectedDSeparated targetX1 u v 0 == some false &&
        selectedDSeparated targetX1 u v remaining == some false then
      let graph := twinDag targetX1
      let atU := !(graph.conditioningAncestors [observedVertex v, 5]).contains (observedVertex u)
      let atV := !(graph.conditioningAncestors [observedVertex u, 5]).contains (observedVertex v)
      some (atU, atV)
    else none

/-- The displayed marks from Figures 4(a,b), with isolated ζ included in (a). -/
def figureGraph (targetX1 : Bool) : MarkedGraph 3 :=
  MarkedGraph.ofAscending fun u v =>
    match targetX1, u.val, v.val with
    | false, 1, 2 => some (false, false)
    | true, 0, 1 => some (false, true)
    | true, 1, 2 => some (true, false)
    | _, _, _ => none

theorem projected_marks_match_figures :
    ∀ (targetX1 : Bool) (u v : Fin 3),
      (projectedGraph targetX1).marks u v = (figureGraph targetX1).marks u v := by decide

theorem singleton_separations_match_figures (targetX1 : Bool) (u v : Fin 3) (cond : BitVec 3)
    (legal : MarkedGraph.LegalQuery u v cond) :
    selectedDSeparated targetX1 u v cond = some (!(figureGraph targetX1).mConnected u v cond) := by
  have checked : ∀ (targetX1 : Bool) (u v : Fin 3) (cond : Fin 8),
      MarkedGraph.LegalQuery u v (BitVec.ofFin cond) →
      selectedDSeparated targetX1 u v (BitVec.ofFin cond) =
        some (!(figureGraph targetX1).mConnected u v (BitVec.ofFin cond)) := by
    unfold MarkedGraph.LegalQuery
    decide
  exact checked targetX1 u v cond.toFin legal

/-- On the observed vertex order, conditioning mask 2 selects X₁. -/
theorem indicator_separation_flip :
    selectedDSeparated true 0 2 0 = some true ∧
      selectedDSeparated true 0 2 2 = some false := by decide

end

end OpenCausalScience.Papers.DaiEtAl2025.ClinicalProjection
