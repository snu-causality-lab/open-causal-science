module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Papers.SaadatiTian2019.Criterion
public import OpenCausalScience.Papers.Tian2008.PolicyFormula
public import OpenCausalScience.Papers.TianPearl2003.IdentifyReachability

/-! # Figure 3 policy and atomic queries

Tian (2008), Section 5.2, Eqs. (41)–(44). The projected graph
keeps the bow at X1–Z2. A binary fixture with positive observed
cells demonstrates Eq. (41) and witnesses the nonidentification of
the larger joint query in Eq. (42).
Source: https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=7
-/

namespace OpenCausalScience.Papers.Tian2008.Figure3

open Probability.FiniteSummation
open SaadatiTian2019.Criterion (cutIncoming)
open TianPearl2003.IdentifyRecurrence (ancestors)

@[expose] public section

/-- Vertex order is Z1, X1, Z2, X2, Z3, X3, Y. -/
def directedEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (2, 3), (3, 5), (4, 5), (1, 6), (5, 6), (4, 6)]

def bidirectedEdges : List (Fin 7 × Fin 7) := [(1, 2), (3, 4)]

def graph : MixedGraph 7 := MixedGraph.ofArcs directedEdges bidirectedEdges

def actions : List (Fin 7) := [1, 3, 5]
def covariates : List (Fin 7) := [0, 2, 4]

def policyEdges : List (Fin 7 × Fin 7) := covariates.zip actions

def policyGraph : MixedGraph 7 :=
  MixedGraph.ofArcs
    (directedEdges.filter (fun (_, v) => !actions.contains v) ++ policyEdges)
    (bidirectedEdges.filter (fun (u, v) => !actions.contains u && !actions.contains v))

theorem policy_mutilation_edges :
    ∀ u a v b, policyGraph.edge u a v b =
      ((cutIncoming graph actions.contains).edge u a v b ||
        (MixedGraph.ofArcs policyEdges []).edge u a v b) := by decide +kernel

def policyAncestors : List (Fin 7) := ancestors policyGraph (List.finRange 7) [6]

def retainedActions : List (Fin 7) := actions.filter policyAncestors.contains
def retainedCovariates : List (Fin 7) := covariates.filter policyAncestors.contains

theorem retained_ancestors :
    retainedActions = [1, 5] ∧ retainedCovariates = [0, 4] := by decide +kernel

theorem policy_ancestor_vertices :
    policyAncestors = [0, 1, 4, 5, 6] := by decide +kernel

theorem reduced_kernel_variables :
    retainedCovariates ++ [6] = [0, 4, 6] := by decide +kernel

structure Cell where
  z1 : Bool
  x1 : Bool
  z2 : Bool
  x2 : Bool
  z3 : Bool
  x3 : Bool
  y : Bool
  deriving DecidableEq

def bits : List Bool := [false, true]

def cells : List Cell :=
  bits.flatMap fun z1 => bits.flatMap fun x1 => bits.flatMap fun z2 =>
    bits.flatMap fun x2 => bits.flatMap fun z3 => bits.flatMap fun x3 =>
      bits.map fun y => ⟨z1, x1, z2, x2, z3, x3, y⟩

def bernoulli (p : Rat) (b : Bool) : Rat := if b then p else 1 - p
def bit (b : Bool) : Rat := if b then 1 else 0

def z1Mass (z1 : Bool) : Rat := bernoulli (1/4) z1

def x1Mass (z1 u1 x1 : Bool) : Rat :=
  bernoulli ((if z1 then 2 else 1) * (1 + 2 * bit u1) / 8) x1

def z2Mass (secondModel x1 u1 z2 : Bool) : Rat :=
  bernoulli
    (if !x1 then 1/4 else
      if secondModel then (if u1 then 3/8 else 7/8) else (if u1 then 5/8 else 1/8))
    z2

def x2Mass (z2 u2 x2 : Bool) : Rat := bernoulli ((1 + bit z2 + bit u2) / 4) x2
def z3Mass (u2 z3 : Bool) : Rat := bernoulli ((1 + 2 * bit u2) / 4) z3
def x3Mass (x2 z3 x3 : Bool) : Rat := bernoulli ((1 + bit x2 + bit z3) / 4) x3

def outcomeMass (x1 x3 z3 y : Bool) : Rat :=
  bernoulli ((1 + bit x1 + bit x3 + bit z3) / 5) y

/-- Fair, independent U1 and U2, with independent local randomizations
at the observed vertices. 'actionMass' is the product of the three
action kernels for the regime being evaluated. -/
def regimeCell (secondModel : Bool) (cell : Cell)
    (actionMass : Bool → Bool → Rat) : Rat :=
  sumOver bits fun u1 => sumOver bits fun u2 =>
    (1/4 : Rat) * z1Mass cell.z1 * z2Mass secondModel cell.x1 u1 cell.z2 *
      z3Mass u2 cell.z3 * outcomeMass cell.x1 cell.x3 cell.z3 cell.y * actionMass u1 u2

def observedCell (secondModel : Bool) (cell : Cell) : Rat :=
  regimeCell secondModel cell fun u1 u2 =>
    x1Mass cell.z1 u1 cell.x1 * x2Mass cell.z2 u2 cell.x2 * x3Mass cell.x2 cell.z3 cell.x3

def policyCell (secondModel flipMiddle : Bool) (cell : Cell) : Rat :=
  regimeCell secondModel cell fun _ _ => bit
    (cell.x1 == cell.z1 && cell.x2 == (cell.z2 != flipMiddle) && cell.x3 == cell.z3)

def policyValue (secondModel flipMiddle : Bool) : Rat :=
  sumOver (cells.filter (·.y)) (policyCell secondModel flipMiddle)

def observedMass (secondModel : Bool) (event : Cell → Bool) : Rat :=
  sumOver (cells.filter event) (observedCell secondModel)

def observedOutcomeConditional (secondModel x1 x3 z3 y : Bool) : Rat :=
  let context (cell : Cell) := cell.x1 == x1 && cell.x3 == x3 && cell.z3 == z3
  observedMass secondModel (fun cell => context cell && cell.y == y) /
    observedMass secondModel context

def equation41Value (secondModel : Bool) : Rat :=
  sumOver bits fun z1 => sumOver bits fun z3 =>
    observedOutcomeConditional secondModel z1 z3 z3 true *
      observedMass secondModel (fun cell => cell.z1 == z1) *
      observedMass secondModel (fun cell => cell.z3 == z3)

/-- A joint (Y, Z1, Z2, Z3) cell under do(X1 = x1, X2 = x2, X3 = x3)
at the action values carried by the cell. -/
def atomicCell (secondModel : Bool) (cell : Cell) : Rat :=
  regimeCell secondModel cell fun _ _ => 1

def atomicCovariateMass (secondModel : Bool) (cell : Cell) : Rat :=
  sumOver bits fun value => atomicCell secondModel { cell with y := value }

/-- Y = Z1 = Z2 = Z3 = 1 under do(X1 = 1, X2 = 0, X3 = 1). -/
def atomicJointCell (secondModel : Bool) : Rat :=
  atomicCell secondModel ⟨true, true, true, false, true, true, true⟩

theorem observed_cells_agree (cell : Cell) :
    observedCell false cell = observedCell true cell := by
  obtain ⟨z1, x1, z2, x2, z3, x3, y⟩ := cell
  cases z1 <;> cases x1 <;> cases z2 <;> cases x2 <;> cases z3 <;> cases x3 <;>
    cases y <;> decide +kernel

theorem observed_cells_positive (secondModel : Bool) (cell : Cell) :
    0 < observedCell secondModel cell := by
  obtain ⟨z1, x1, z2, x2, z3, x3, y⟩ := cell
  cases secondModel <;> cases z1 <;> cases x1 <;> cases z2 <;> cases x2 <;>
    cases z3 <;> cases x3 <;> cases y <;> decide +kernel

theorem observed_mass_one (secondModel : Bool) :
    sumOver cells (observedCell secondModel) = 1 := by
  cases secondModel <;> decide +kernel

theorem policy_fixture_values (secondModel flipMiddle : Bool) :
    policyValue secondModel flipMiddle = 9/20 := by
  cases secondModel <;> cases flipMiddle <;> decide +kernel

theorem atomic_fixture_values :
    atomicJointCell false = 3/80 ∧ atomicJointCell true = 1/16 := by decide +kernel

theorem equation41_fixture_values (secondModel : Bool) :
    equation41Value secondModel = 9/20 := by
  cases secondModel <;> decide +kernel

theorem policy_value_eq_equation41 (secondModel flipMiddle : Bool) :
    policyValue secondModel flipMiddle = equation41Value secondModel := by
  rw [policy_fixture_values, equation41_fixture_values]

theorem atomic_conditional_eq_kernel (secondModel : Bool) (cell : Cell) :
    atomicCell secondModel cell / atomicCovariateMass secondModel cell =
      outcomeMass cell.x1 cell.x3 cell.z3 cell.y := by
  obtain ⟨z1, x1, z2, x2, z3, x3, y⟩ := cell
  cases secondModel <;> cases z1 <;> cases x1 <;> cases z2 <;> cases x2 <;>
    cases z3 <;> cases x3 <;> cases y <;> decide +kernel

theorem observed_conditional_eq_kernel (secondModel x1 x3 z3 y : Bool) :
    observedOutcomeConditional secondModel x1 x3 z3 y = outcomeMass x1 x3 z3 y := by
  cases secondModel <;> cases x1 <;> cases x3 <;> cases z3 <;> cases y <;> decide +kernel

theorem atomic_conditional_eq_observed (secondModel : Bool) (cell : Cell) :
    atomicCell secondModel cell / atomicCovariateMass secondModel cell =
      observedOutcomeConditional secondModel cell.x1 cell.x3 cell.z3 cell.y := by
  rw [atomic_conditional_eq_kernel, observed_conditional_eq_kernel]

theorem atomic_covariate_fixture_values :
    atomicCovariateMass false ⟨true, true, true, false, true, true, true⟩ = 3/64 ∧
      atomicCovariateMass true ⟨true, true, true, false, true, true, true⟩ = 5/64 := by
  decide +kernel

theorem atomic_joint_nonidentification :
    (∀ cell, observedCell false cell = observedCell true cell) ∧
      (∀ cell, 0 < observedCell false cell) ∧ atomicJointCell false ≠ atomicJointCell true := by
  refine ⟨observed_cells_agree, observed_cells_positive false, ?_⟩
  rw [atomic_fixture_values.1, atomic_fixture_values.2]
  decide +kernel

end
end OpenCausalScience.Papers.Tian2008.Figure3
