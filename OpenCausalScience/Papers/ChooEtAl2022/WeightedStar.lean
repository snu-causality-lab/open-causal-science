module
public import OpenCausalScience.Papers.ChooEtAl2022.AtomicVerification

/-! A four-vertex instance of the star example in the NeurIPS 2022
paper's §3.1 and Appendix E.6. It compares the atomic-cost objective
and the cardinality objective against exact ideal-cut signatures. -/

namespace OpenCausalScience.Papers.ChooEtAl2022.WeightedStar

open OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph
open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.ChooEtAl2022.AtomicVerification

@[expose] public section

def star : DAG 4 where
  edge u v := u == 0 && v != 0
  rank := Fin.val
  edge_increases u v h := by
    have vertices : u = 0 ∧ v ≠ 0 := by simpa using h
    have nonzero : v.val ≠ 0 := fun same => vertices.2 (Fin.ext same)
    have root : u.val = 0 := congrArg Fin.val vertices.1
    omega

def orientationAt (root : Fin 4) : DAG 4 :=
  orientSkeleton star (root :: (List.finRange 4).filter (· != root))

/-- For each root, compare exact perfect-cut signatures with all four
possible roots in the observational star class. -/
def verifyingTest (nodes : List (Fin 4)) : Bool :=
  ((List.finRange 4).filter fun root =>
    cutSignaturesMatch ((fun _ => false) :: nodes.map singleton) star
      (orientationAt root)) == [0]

def coveredEdges : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun u => (List.finRange 4).filterMap fun v =>
    if star.edge u v && (List.finRange 4).all
      (fun w => w == u || w == v || star.edge w u == star.edge w v) then some (u, v)
    else none

def candidateSets : List (List (Fin 4)) :=
  (List.range 16).map fun mask => (List.finRange 4).filter (fun v => mask.testBit v.val)

def verifyingSets : List (List (Fin 4)) := candidateSets.filter verifyingTest

def starWeight (v : Fin 4) : Nat := if v = 0 then 10 else 1

def weightMinimizers (cost : Fin 4 → Nat) : List (List (Fin 4)) :=
  verifyingSets.filter fun nodes => verifyingSets.all fun alternative =>
    decide ((nodes.map cost).sum ≤ (alternative.map cost).sum)

section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option cbv.maxSteps 2500000

theorem star_verification_iff_cover_replay :
    coveredEdges = [(0, 1), (0, 2), (0, 3)] ∧
      verifyingSets.length = 9 ∧
      (candidateSets.all fun nodes => verifyingTest nodes ==
        coveredEdges.all (fun (u, v) => nodes.contains u || nodes.contains v)) = true := by
  cbv <;> decide

theorem weighted_star_replay :
    weightMinimizers (fun _ => 1) = [[0]] ∧
      weightMinimizers starWeight = [[1, 2, 3]] ∧
      weightMinimizers (fun v => starWeight v + 1) = [[1, 2, 3]] := by
  cbv <;> decide

end

end
end OpenCausalScience.Papers.ChooEtAl2022.WeightedStar
