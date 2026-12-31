module
public import OpenCausalScience.Papers.AnderssonEtAl1997.EssentialGraph
public import OpenCausalScience.Papers.HenckelEtAl2022.DAGOSet

/-! # Reversible shortcut in the LOAD projection

Schubert, Claassen and Magliacane (AISTATS 2026), Lemma 4.4 and Appendix
D.6. The input is the identifiable example in the authors' README.
We keep vertex 1 as an isolated label in both projected DAGs.
Sources: https://proceedings.mlr.press/v300/schubert26a.html
and https://github.com/Matyasch/load/blob/7febfc68d477b82b07e52aa50e454339f6e0ebcd/README.md#examples
-/

namespace OpenCausalScience.Papers.SchubertEtAl2026LOAD.ProjectionExample

open AnderssonEtAl1997.EssentialGraph
open HenckelEtAl2022.DAGOSet (DirectedPath)
open VermaPearl1990.DAGEquivalence
open VermaPearl1990.Equivalence

@[expose] public section

def source : DAG 5 where
  edge u v := ((u == 0 || u == 4) && v == 1) ||
    ((u == 1 || u == 3) && v == 2) || ((u == 3 || u == 4) && v == 0)
  rank v := match v.val with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | _ => 0
  edge_increases := by decide +kernel

theorem all_source_arrows_compelled :
    ∀ u v, source.edge u v = true → Compelled source u v := by
  have first : UnshieldedCollider source 3 0 4 := by
    unfold UnshieldedCollider Adjacent HeadToHead
    decide +kernel
  have second : UnshieldedCollider source 3 2 1 := by
    unfold UnshieldedCollider Adjacent HeadToHead
    decide +kernel
  intro u v edge H same
  have no31 : ¬ Adjacent source 3 1 := by unfold Adjacent; decide +kernel
  have missing31 : ¬ Adjacent H 3 1 :=
    fun h => no31 ((sameSkeleton_of_sameDConnections same 3 1).mpr h)
  have h30 := (collider_arrows_compelled first).1 H same
  have h40 := (collider_arrows_compelled first).2 H same
  have h32 := (collider_arrows_compelled second).1 H same
  have h12 := (collider_arrows_compelled second).2 H same
  have h01 : H.edge 0 1 = true := by
    have adj := (sameSkeleton_of_sameDConnections same 0 1).mp (Or.inl rfl)
    apply adj.resolve_right
    intro reverse
    have unexpected : UnshieldedCollider H 3 0 1 :=
      ⟨by decide, missing31, h30, reverse⟩
    have initial := (sameUnshieldedColliders_of_sameDConnections same 3 0 1).mpr unexpected
    exact Bool.noConfusion initial.2.2.2
  have h41 : H.edge 4 1 = true := by
    have adj := (sameSkeleton_of_sameDConnections same 4 1).mp (Or.inl rfl)
    exact adj.resolve_right fun reverse =>
      H.no_directed_cycle 4 (.extend (.extend (.single h40) h01) reverse)
  have labels : ∀ a b : Fin 5, source.edge a b = true →
      a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 3 ∧ b = 0 ∨
      a = 3 ∧ b = 2 ∨ a = 4 ∧ b = 0 ∨ a = 4 ∧ b = 1 := by decide +kernel
  rcases labels u v edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h12
  · exact h30
  · exact h32
  · exact h40
  · exact h41

theorem possible_descendants_of_treatment (v : Fin 5) :
    source.DirectedWalk 0 v ↔ v = 1 ∨ v = 2 := by
  constructor
  · intro walk
    have next : ∀ a b : Fin 5, (a = 0 ∨ a = 1 ∨ a = 2) →
        source.edge a b = true → b = 1 ∨ b = 2 := by decide +kernel
    induction walk with
    | single arrow => exact next _ _ (.inl rfl) arrow
    | extend _ arrow ih => exact next _ _ (.inr ih) arrow
  · rintro (rfl | rfl)
    · exact .single rfl
    · exact .extend (.single (v := (1 : Fin 5)) rfl) rfl

/-- The omitted vertex has at most one child, so it cannot induce a
bidirected shortcut in the literal projection. -/
theorem omitted_vertex_cannot_induce_bidirected :
    ∀ u v : Fin 5, source.edge 1 u = true → source.edge 1 v = true → u = v := by
  decide +kernel

def projected : DAG 5 where
  edge u v := ((u == 3 || u == 4) && (v == 0 || v == 2)) || (u == 0 && v == 2)
  rank v := if v == 0 then 1 else if v == 2 then 2 else 0
  edge_increases := by decide +kernel

def reversedShortcut : DAG 5 where
  edge u v := ((u == 3 || u == 4) && (v == 0 || v == 2)) || (u == 2 && v == 0)
  rank v := if v == 2 then 1 else if v == 0 then 2 else 0
  edge_increases := by decide +kernel

/-- The literal cut removes only 1. A shortcut can then visit 1 at most once. -/
theorem projected_edges (u v : Fin 5) :
    projected.edge u v = true ↔
      u ≠ 1 ∧ v ≠ 1 ∧ DirectedPath source (· = 1) u v := by
  have edges : ∀ a b : Fin 5, projected.edge a b = true ↔
      a ≠ 1 ∧ b ≠ 1 ∧ (source.edge a b = true ∨
        source.edge a 1 = true ∧ source.edge 1 b = true) := by decide +kernel
  rw [edges u v]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro (edge | ⟨first, last⟩)
    · exact .single edge
    · exact .prepend first rfl (.single last)
  · intro path
    cases path with
    | single edge => exact .inl edge
    | @prepend _ mid _ first midHidden rest =>
      change mid = 1 at midHidden
      subst mid
      cases rest with
      | single last => exact .inr ⟨first, last⟩
      | @prepend _ m _ loop hidden _ =>
        change m = 1 at hidden
        subst m
        exact False.elim (Bool.noConfusion loop)

theorem projected_dags_markov_equivalent : SameDConnections projected reversedShortcut :=
  signaturesMatch_iff_same_dConnections.mp (by decide +kernel)

theorem projected_treatment_shortcut_reversible : Reversible projected 0 2 := by
  exact ⟨⟨projected, fun _ _ _ => Iff.rfl, rfl⟩,
    ⟨reversedShortcut, projected_dags_markov_equivalent, rfl⟩⟩

theorem literal_projection_shortcut_not_compelled : ¬ Compelled projected 0 2 :=
  (unoriented_iff_reversible.mpr projected_treatment_shortcut_reversible).2.1

/-- A DAG as a CPDAG would require every one of its arrows to be compelled. -/
theorem literal_projection_not_cpdag :
    ¬ (∀ u v, projected.edge u v = true → Compelled projected u v) :=
  fun all => literal_projection_shortcut_not_compelled (all 0 2 rfl)

theorem projected_outcome_parents_excluding_treatment :
    ∀ v : Fin 5, v ≠ 0 ∧ projected.edge v 2 = true ↔ v = 3 ∨ v = 4 := by
  decide +kernel

end
end OpenCausalScience.Papers.SchubertEtAl2026LOAD.ProjectionExample
