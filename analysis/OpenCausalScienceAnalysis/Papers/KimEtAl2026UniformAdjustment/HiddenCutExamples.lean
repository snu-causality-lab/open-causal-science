import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointHiddenCutAlgorithm
import OpenCausalScience.Discovery.DAGGraphoid
import OpenCausalScience.Graph.MixedSeparationExecutable

namespace NPAdjustment.JointHiddenCut.ExecutionCheck

open CtfLean.BowDownward (Rel)
open NPAdjustment.JointTerminalCuts
open scoped NPAdjustment.JointCutDecisions NPAdjustment.JointHiddenCut

private def treatments (v : Fin n) : Prop := v.val = 0 ∨ v.val = 1

private instance : DecidablePred (treatments (n := n)) := fun v => by
  unfold treatments
  infer_instance

private def sharedEdges (u v : Fin 4) : Prop :=
  (u = 3 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 1) ∧ v = 2)

private instance : DecidableRel sharedEdges := fun u v => by
  unfold sharedEdges
  infer_instance

private def sharedObserved (hide : Bool) (v : Fin 4) : Prop :=
  hide = false ∨ v ≠ 3

private instance (hide : Bool) : DecidablePred (sharedObserved hide) := fun v => by
  unfold sharedObserved
  infer_instance

private def shared (hide : Bool) : Option (Finset (Fin 4)) :=
  run (e := sharedEdges) (A := treatments) (obs := sharedObserved hide)
    (a := 0) (y := 2) (by decide)
    (fun v hv => .inr (by
      intro eq
      subst v
      exact (by decide : ¬ treatments (3 : Fin 4)) hv))
    (.inr (by decide)) (by decide)

private def verify (name : String) (test : Unit → Bool) : IO Unit := do
  IO.println ("Running " ++ name)
  if test () then IO.println ("Passed " ++ name)
  else throw (IO.userError ("Unexpected return for " ++ name))

private def smallEdges (u v : Fin 3) : Prop :=
  treatments u ∧ v = 2

private instance : DecidableRel smallEdges := fun u v => by
  unfold smallEdges
  infer_instance

private def small : Option (Finset (Fin 3)) :=
  run (e := smallEdges) (A := treatments) (obs := fun _ => True)
    (a := 0) (y := 2) (by decide) (fun _ _ => trivial) trivial (by decide)

#eval verify "proper-path optimum" (fun _ => small == some ∅)
#eval verify "proper-path optimum with an adjustment vertex" (fun _ => shared false == some {3})
#eval verify "infeasible with a path" (fun _ => shared true == none)

-- A₁→X→C←U→Y with A₁,A₂→Y. The prepared search tables keep C available
-- for the witnessing cut and join C to the outcome-side root.
private def colliderTables : SearchTables (Fin 3) (Fin 6) where
  source := 0
  target := 1
  baseline := {(0, 0), (1, 1), (2, 2)}
  labels := {(3, 2, 2)}
  allowed := {2, 3}
  excluded := {3}
  colliders := ∅
  roots := {5}
  adjacency := {(3, 5), (5, 3)}

#eval verify "Condition I violation in the cut loop"
  (fun _ => (checkCut colliderTables (fun v => v == 1)).1)

private def chainTables : SearchTables (Fin 3) (Fin 6) :=
  {colliderTables with
    colliders := {2},
    adjacency := {(3, 2), (2, 3), (2, 5), (5, 2)}
  }

#eval verify "Condition I violation through an internal collider"
  (fun _ => (checkCut chainTables (fun v => v == 1)).1)

-- Figure "One graph for the construction and optimality results":
-- A₁, A₂, Y, V₁, V₂, V₃, V₄, V₅, U₁, U₂, in that order.
private def workedEdges (u v : Fin 10) : Bool :=
  ([(1, 6), (6, 2), (3, 6), (0, 2), (0, 7), (8, 7), (8, 4), (9, 4),
    (9, 6), (4, 5)] : List (Fin 10 × Fin 10)).contains (u, v)

private def workedRank (v : Fin 10) : Nat :=
  ([0, 0, 3, 0, 1, 2, 2, 1, 0, 0] : List Nat).getD v.val 0

private def worked : OpenCausalScience.DAG 10 where
  edge := workedEdges
  rank := workedRank
  edge_increases := by decide +kernel

private def workedBackdoor : OpenCausalScience.DAG 10 where
  edge u v := workedEdges u v && !((u == 0 && v == 2) || (u == 1 && v == 6))
  rank := workedRank
  edge_increases := by decide +kernel

private def workedTreatments (v : Fin 10) : Bool := v == 0 || v == 1

private def workedAdjustment (bits : Fin 16) (v : Fin 10) : Bool :=
  (v == 3 && bits.val.testBit 0) || (v == 4 && bits.val.testBit 1) ||
    (v == 5 && bits.val.testBit 2) || (v == 7 && bits.val.testBit 3)

#eval verify "preprint worked graph: validity of all 16 allowed subsets" (fun _ =>
  let g := OpenCausalScience.Discovery.dagAsMixed workedBackdoor
  (List.finRange 16).all fun bits =>
    let z := workedAdjustment bits
    g.mSeparated workedTreatments (· == 2) z == !(z 7 && (z 4 || z 5)))

#eval verify "preprint worked graph: collider and additional covariates" (fun _ =>
  let g := OpenCausalScience.Discovery.dagAsMixed worked
  let base : Fin 10 → Bool := fun v => v == 3 || v == 4
  g.mSeparated workedTreatments (· == 4) (· == 3) &&
    g.mSeparated workedTreatments (· == 5) base &&
    !(g.mSeparated workedTreatments (· == 7) base))

end NPAdjustment.JointHiddenCut.ExecutionCheck
