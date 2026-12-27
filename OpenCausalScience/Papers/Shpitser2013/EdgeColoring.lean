module
public import OpenCausalScience.Papers.Shpitser2013.RecantingDistrict

/-! # Path selection and edge coloring in Appendix A.3

The green arrows are the union of the arrows on selected paths. Reading
all-green proper paths from these arrows can add paths to the input set.
Source: https://arxiv.org/pdf/1205.0241v2#page=48
-/

namespace OpenCausalScience.Papers.Shpitser2013.EdgeColoring

open TianPearl2003.IdentifyRecurrence (Vertices district)
open RecantingDistrict

@[expose] public section

variable {n : Nat}

def arrows (source : Fin n) : Vertices n → List (Fin n × Fin n)
  | [] => []
  | next :: rest => (source, next) :: arrows next rest

def greenArrows (selected : List (Fin n × Vertices n)) : List (Fin n × Fin n) :=
  selected.flatMap fun (source, tail) => arrows source tail

def allGreen (selected : List (Fin n × Vertices n)) : PathSelection n :=
  fun source first tail =>
    (arrows source (first :: tail)).all (greenArrows selected).contains

theorem selected_is_green {selected : List (Fin n × Vertices n)}
    {source first : Fin n} {tail : Vertices n}
    (chosen : (source, first :: tail) ∈ selected) :
    allGreen selected source first tail = true := by
  apply List.all_eq_true.mpr
  intro arrow occurs
  exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨_, chosen, occurs⟩)

def marked (u : Fin 3) (atU : Bool) (v : Fin 3) (atV : Bool) : Bool :=
  match atU, atV with
  | false, true => decide (u.val + 1 = v.val)
  | true, false => decide (v.val + 1 = u.val)
  | _, _ => false

def chain : MixedGraph 3 where
  edge := marked
  symmetric := by
    intro u a v b
    cases a <;> cases b <;> rfl
  loop_free := by decide +kernel
  no_arrow_of_undirected := by simp [marked]

def selectedChainPaths : List (Fin 3 × Vertices 3) := [(0, [1, 2])]

def literalChain : PathSelection 3 :=
  fun source first tail => selectedChainPaths.contains (source, first :: tail)

theorem chain_path_selection_differs_from_edge_coloring :
    district chain (ancestralRegion chain [0] [1, 2]) 1 = [1] ∧
    recants chain [0] [1, 2] literalChain = true ∧
    recants chain [0] [1, 2] (allGreen selectedChainPaths) = false := by
  decide +kernel

theorem all_chain_arrows_are_green :
    ∀ u v, chain.edge u false v true = true → (u, v) ∈ greenArrows selectedChainPaths := by
  decide +kernel

end
end OpenCausalScience.Papers.Shpitser2013.EdgeColoring
