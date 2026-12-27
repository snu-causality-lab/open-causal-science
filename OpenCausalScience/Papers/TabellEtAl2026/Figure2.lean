module
public import OpenCausalScience.Papers.TabellEtAl2026.Pruning

/-! The source restriction in Figure 2(a) and a matched positive case. -/

namespace OpenCausalScience.Papers.TabellEtAl2026.Figure2

open Identification (SourceKernel)
open Pruning

@[expose] public section

abbrev x : Fin 3 := 0
abbrev y : Fin 3 := 1
abbrev z : Fin 3 := 2

def arrow (u v : Fin 3) : Bool := ((u == x) && (v == y || v == z)) || ((u == y) && (v == z))

def graph : MixedGraph 3 where
  edge u a v b := if a && !b then arrow v u
    else if !a && b then arrow u v else false
  symmetric := by intro u a v b; cases a <;> cases b <;> rfl
  loop_free := by cbv <;> decide
  no_arrow_of_undirected := by intro u v w mark impossible; simp at impossible

def pz : SourceKernel 3 := ⟨(· == z), (fun _ => false), (fun _ => false)⟩
def pxyGivenZ : SourceKernel 3 := ⟨(· != z), (fun _ => false), (· == z)⟩
def pyzDoX : SourceKernel 3 := ⟨(· != x), (· == x), (fun _ => false)⟩

def keep : Fin 3 → Bool := fun v => (graph.ancestorVertices (· == y)).contains v

theorem separate_sources_fail_guard :
    sourceGuard graph (· == y) [pz, pxyGivenZ] = false ∧
      (pz.restrict keep).isNone = true ∧ (pxyGivenZ.restrict keep).isNone = true := by cbv <;> decide

theorem joint_experiment_can_be_marginalized :
    sourceGuard graph (· == y) [pyzDoX] = true ∧
      ((pyzDoX.restrict keep).map (fun source =>
        (List.finRange 3).filter source.outcomes)) = some [y] := by cbv <;> decide

end
end OpenCausalScience.Papers.TabellEtAl2026.Figure2
