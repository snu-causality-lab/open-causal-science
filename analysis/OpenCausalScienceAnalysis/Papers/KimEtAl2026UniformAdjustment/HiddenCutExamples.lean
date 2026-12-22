import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointHiddenCutAlgorithm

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
private def workedEdges (u v : Fin 10) : Prop :=
  ([(1, 6), (6, 2), (3, 6), (0, 2), (0, 7), (8, 7), (8, 4), (9, 4),
    (9, 6), (4, 5)] : List (Fin 10 × Fin 10)).contains (u, v) = true

private instance : DecidableRel workedEdges := fun u v => by
  unfold workedEdges
  infer_instance

private def workedObserved (v : Fin 10) : Prop := v.val < 8

private instance : DecidablePred workedObserved := fun v => by
  unfold workedObserved
  infer_instance

#eval verify "preprint worked graph returns {V1,V2}" (fun _ =>
  run (e := workedEdges) (obs := workedObserved) (A := treatments)
    (a := 0) (y := 2) (by decide) (by decide) (by decide) (by decide) == some {3, 4})

end NPAdjustment.JointHiddenCut.ExecutionCheck
