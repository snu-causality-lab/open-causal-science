module
public import OpenCausalScience.Papers.WienobstEtAl2023.Example4

/-! Wienöbst, Bannach and Liśkiewicz (JMLR 2023), §3.2, Proposition 4
and the product formula preceding Theorem 5.

The counting theorem assumes the independent-extension characterization:
combining the component AMOs with the fixed arrows gives every extension,
and restricting an extension to its components recovers the choices.

https://www.jmlr.org/papers/volume24/22-0495/22-0495.pdf#page=9 -/

namespace OpenCausalScience.Papers.WienobstEtAl2023.InterventionalComponentProduct

open OpenCausalScience.Papers.WienobstEtAl2023.Example4 (colliderFreeOrders)

@[expose] public section

/-- Cartesian product of the lists of acyclic moral orientations. -/
def componentChoices : List (List α) → List (List α)
  | [] => [[]]
  | alternatives :: rest =>
    alternatives.flatMap fun orientation => (componentChoices rest).map (orientation :: ·)

theorem component_choices_length (choices : List (List α)) :
    (componentChoices choices).length = (choices.map List.length).prod := by
  induction choices with
  | nil => rfl
  | cons first rest ih =>
    have replicated (l : List α) :
        (l.map fun _ => (componentChoices rest).length).sum =
          l.length * (componentChoices rest).length := by
      induction l with
      | nil => simp
      | cons head tail ht =>
        simp only [List.map_cons, List.sum_cons, ht, List.length_cons, Nat.succ_mul]
        exact Nat.add_comm _ _
    simp only [componentChoices, List.length_flatMap, List.length_map, List.map_cons, List.prod_cons]
    rw [replicated, ih]

theorem component_choices_nodup (choices : List (List α))
    (distinct : ∀ option ∈ choices, List.Nodup option) : (componentChoices choices).Nodup := by
  induction choices with
  | nil => simp [componentChoices]
  | cons first rest ih =>
    change List.Pairwise (· ≠ ·)
      (first.flatMap fun orientation => (componentChoices rest).map (orientation :: ·))
    rw [List.pairwise_flatMap]
    constructor
    · intro a _
      exact (ih fun l hl => distinct l (List.mem_cons_of_mem _ hl)).map _ (by
        intro x y different
        exact fun h => different (List.cons.inj h).2)
    · exact (distinct first (by simp)).imp (by
        intro a b different x hx y hy equal
        obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
        exact different (List.cons.inj equal).1)

/-- Count distinct global DAGs by the component product. The assumptions
are the independent AMO assembly and component restriction of
Proposition 4, and duplicate-free enumerations of orientations and
DAGs. The theorem does not use an order count in place of a DAG count. -/
theorem extension_count_eq_component_product (choices : List (List α)) (extensions : List β)
    (assemble : List α → β) (restrict : β → List α)
    (distinctChoices : ∀ option ∈ choices, List.Nodup option)
    (distinctExtensions : extensions.Nodup)
    (restrictAssembly : ∀ option ∈ componentChoices choices, restrict (assemble option) = option)
    (complete : ∀ dag, dag ∈ extensions ↔ ∃ option ∈ componentChoices choices, assemble option = dag) :
    extensions.length = (choices.map List.length).prod := by
  have mappedDistinct : ((componentChoices choices).map assemble).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    unfold List.Nodup at distinctChoices
    have pairwise := component_choices_nodup choices distinctChoices
    apply pairwise.imp_of_mem
    intro x y hx hy different equal
    exact different ((restrictAssembly x hx).symm.trans
      ((congrArg restrict equal).trans (restrictAssembly y hy)))
  have permutation : extensions.Perm ((componentChoices choices).map assemble) :=
    (List.perm_ext_iff_of_nodup distinctExtensions mappedDistinct).mpr
      (fun dag => (complete dag).trans List.mem_map.symm)
  simpa only [List.length_map, component_choices_length] using permutation.length_eq

/-- A CPDAG with a three-vertex path and an independent single edge. -/
def pathAndEdge : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (3, 4)]

def dagOrientations : List (List (Fin 5 × Fin 5)) :=
  (colliderFreeOrders pathAndEdge).eraseDups

def singletonParents (target : Fin 5) (arrows : List (Fin 5 × Fin 5)) : List (Fin 5) :=
  (arrows.filter fun a => a.2 == target).map Prod.fst

/-- A block after an ideal singleton cut is identified by the arrows
into the intervened vertex, under the fixed observational skeleton. -/
def outcomeBlock (parents : List (Fin 5)) : List (List (Fin 5 × Fin 5)) :=
  dagOrientations.filter fun arrows => singletonParents 0 arrows == parents

def blockParents : List (List (Fin 5)) :=
  (dagOrientations.map (singletonParents 0)).eraseDups

def blockCounts : List Nat := blockParents.map fun parents => (outcomeBlock parents).length

def unresolvedEdges (arrows : List (List (Fin 5 × Fin 5))) : List (Fin 5 × Fin 5) :=
  pathAndEdge.filter fun (u, v) =>
    arrows.any (·.contains (u, v)) && arrows.any (·.contains (v, u))

/-- In this example all unresolved components are isolated edges.
Singleton vertices contribute a factor of one. -/
def unresolvedComponentCounts (parents : List (Fin 5)) : List Nat :=
  (unresolvedEdges (outcomeBlock parents)).map fun edge =>
    (colliderFreeOrders [edge]).eraseDups.length

section
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 3500000

theorem path_and_edge_singleton_component_product :
    dagOrientations.length = 6 ∧ blockParents = [[], [1]] ∧
      blockCounts = [2, 4] ∧
      unresolvedEdges (outcomeBlock []) = [(3, 4)] ∧
      unresolvedEdges (outcomeBlock [1]) = [(1, 2), (3, 4)] ∧
      unresolvedComponentCounts [] = [2] ∧
      unresolvedComponentCounts [1] = [2, 2] ∧
      blockParents.map (fun parents => (unresolvedComponentCounts parents).prod) = blockCounts := by
  cbv <;> decide

end

end
end OpenCausalScience.Papers.WienobstEtAl2023.InterventionalComponentProduct
