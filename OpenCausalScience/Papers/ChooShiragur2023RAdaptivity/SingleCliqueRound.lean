module
public import OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2
public import OpenCausalScience.Papers.ChooEtAl2022.AtomicVerification

/-! # A current round with one unresolved clique

Choo and Shiragur (UAI 2023), Algorithm 2 line 5, as localized to the
single-clique branch recorded in the CGA active design reference.
https://proceedings.mlr.press/v216/choo23a/choo23a.pdf#page=8

The component has already been isolated from the undirected lines.
The common output of the ordinary single-clique branch and the final
round is its member vertices in graph order. Each vertex is a
separate perfect intervention.
-/

namespace OpenCausalScience.Papers.ChooShiragur2023RAdaptivity.SingleCliqueRound

open OpenCausalScience
open OpenCausalScience.Discovery.SeparatingSystem (ceilLog2)
open OpenCausalScience.Papers.ChooEtAl2022
open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph
open OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2

@[expose] public section

/-- The current-round selector for zero or one unresolved component,
with the nonempty case supplied as a clique's membership predicate.
The outer option records a valid zero-based round index. -/
def chooseSingleCliqueRound {n : Nat} (rounds roundIndex : Nat)
    (component : Option (Target n)) : Option (List (Fin n)) :=
  if roundIndex < rounds then
    some ((List.finRange n).filter (component.getD (fun _ => false)))
  else none

theorem valid_round_selects_members {n rounds roundIndex : Nat} (valid : roundIndex < rounds)
    (clique : Target n) :
    chooseSingleCliqueRound rounds roundIndex (some clique) =
      some ((List.finRange n).filter clique) := by
  simp [chooseSingleCliqueRound, valid]

theorem valid_round_without_lines {n rounds roundIndex : Nat} (valid : roundIndex < rounds) :
    chooseSingleCliqueRound (n := n) rounds roundIndex none = some [] := by
  simp [chooseSingleCliqueRound, valid]

theorem out_of_range_round {n rounds roundIndex : Nat} (invalid : rounds ≤ roundIndex)
    (component : Option (Target n)) :
    chooseSingleCliqueRound rounds roundIndex component = none := by
  simp [chooseSingleCliqueRound, Nat.not_lt_of_ge invalid]

/-- The batch from the sole unresolved clique identifies every compatible
DAG after ideal observations if the prior target family is conservative
and all remaining undirected lines have their endpoints in the clique. -/
theorem chosen_clique_round_identifies {n rounds roundIndex : Nat}
    {prior : List (Target n)} {G : DAG n} {clique : Target n}
    {vertices : List (Fin n)} (valid : roundIndex < rounds)
    (choice : chooseSingleCliqueRound rounds roundIndex (some clique) = some vertices)
    (conservative : Conservative prior)
    (coveredByClique : ∀ u v, Line prior G u v → clique u = true ∧ clique v = true) :
    ∀ H, Equivalent prior G H → Identified (prior ++ vertices.map AtomicVerification.singleton) H := by
  rw [valid_round_selects_members valid] at choice
  cases choice
  apply identified_of_separates_lines conservative
  intro u v line
  have member : u ∈ (List.finRange n).filter clique :=
    List.mem_filter.mpr ⟨List.mem_finRange u, (coveredByClique u v line).1⟩
  refine ⟨AtomicVerification.singleton u, List.mem_map.mpr ⟨u, member, rfl⟩, ?_⟩
  simp [AtomicVerification.singleton, (line_ne line).symm]

/-- The CGA triangle regression targets all three vertices in its
ordinary round. The final round has the same selection if the input
clique is still unresolved. After resolution the component is absent. -/
theorem triangle_round_replay :
    ceilLog2 3 = 2 ∧
    chooseSingleCliqueRound 2 0 (some (fun _ : Fin 3 => true)) = some [0, 1, 2] ∧
    chooseSingleCliqueRound 2 1 (some (fun _ : Fin 3 => true)) = some [0, 1, 2] ∧
    chooseSingleCliqueRound (n := 3) 2 1 none = some [] ∧
    chooseSingleCliqueRound (n := 3) 1 1 none = none := by
  decide

end
end OpenCausalScience.Papers.ChooShiragur2023RAdaptivity.SingleCliqueRound
