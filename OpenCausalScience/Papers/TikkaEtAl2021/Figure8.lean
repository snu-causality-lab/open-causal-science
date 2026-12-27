module
public import OpenCausalScience.Papers.TikkaEtAl2021.Derivation

/-! # Selected observations and transported experiments

Figure 8, Section 6.2, Table 2. The two inputs are P(X,Y,Z|S)
and P(Y,Z|do(X),T). The derivation uses the source's two context
vertices and the published directed and bidirected incidences.
-/

namespace OpenCausalScience.Papers.TikkaEtAl2021.Figure8

open Identification (SourceKernel)
open Derivation (chain)

@[expose] public section

abbrev x : Fin 5 := 0
abbrev y : Fin 5 := 1
abbrev z : Fin 5 := 2
abbrev s : Fin 5 := 3
abbrev t : Fin 5 := 4

def arc (u v : Fin 5) : Bool :=
  (u == x && (v == z || v == s)) || (u == z && v == y) || (u == t && v == z)

def confounded (u v : Fin 5) : Bool := (u == x && v == y) || (u == y && v == x)

def graph : MixedGraph 5 where
  edge u a v b :=
    if a then (if b then confounded u v else arc v u) else (b && arc u v)
  symmetric := by decide +kernel
  loop_free := by decide +kernel
  no_arrow_of_undirected := by intro u v w mark impossible; simp at impossible

def empty : Fin 5 → Bool := fun _ => false
def yz : Fin 5 → Bool := fun v => v == y || v == z

def observation : SourceKernel 5 := ⟨(fun v => v == x || yz v), empty, (· == s)⟩
def experiment : SourceKernel 5 := ⟨yz, (· == x), (· == t)⟩
def target : SourceKernel 5 := ⟨(· == y), (· == x), empty⟩

def replay : Option (SourceKernel 5) := do
  let yzGivenXs ← Derivation.apply graph observation (· == x) .condition
  let zGivenXs ← Derivation.apply graph yzGivenXs (· == y) .marginalize
  let zGivenX ← Derivation.apply graph zGivenXs (· == s) .dropObservations
  let zDoX ← Derivation.apply graph zGivenX (· == x) .observationToAction
  let yGivenZtDoX ← Derivation.apply graph experiment (· == z) .condition
  let yGivenZDoX ← Derivation.apply graph yGivenZtDoX (· == t) .dropObservations
  let yzDoX ← chain yGivenZDoX zDoX
  Derivation.apply graph yzDoX (· == z) .marginalize

theorem reaches_target :
    (replay.map fun q =>
      ((List.finRange 5).filter q.outcomes, (List.finRange 5).filter q.interventions,
        (List.finRange 5).filter q.conditioned)) =
    some ([y], [x], []) := by cbv

/-- An exact positive-cell replay. The target and source mediator laws
differ, while the response law within each mediator cell is shared. -/
def mediator (sourceDomain zValue : Bool) : Rat :=
  if sourceDomain == zValue then 1/4 else 3/4

def response (zValue yValue : Bool) : Rat :=
  if zValue == yValue then 4/5 else 1/5

def sourceJoint (yValue zValue : Bool) : Rat :=
  mediator true zValue * response zValue yValue

def selectedJoint (yValue zValue : Bool) : Rat :=
  (1/4 : Rat) * mediator false zValue * response zValue yValue

def figure8Formula (yValue : Bool) : Rat :=
  ([false, true].map fun zValue =>
    (sourceJoint yValue zValue / (sourceJoint false zValue + sourceJoint true zValue)) *
      ((selectedJoint false zValue + selectedJoint true zValue) / (1/4 : Rat))).sum

theorem positive_cells_recover_exact_effect :
    figure8Formula true = 13/20 ∧
      ([false, true].map fun zValue => mediator false zValue * response zValue true).sum =
        figure8Formula true := by decide +kernel

theorem cannot_drop_transport_before_conditioning :
    (Derivation.apply graph experiment (· == t) .dropObservations).isNone = true := by
  cbv

end
end OpenCausalScience.Papers.TikkaEtAl2021.Figure8
