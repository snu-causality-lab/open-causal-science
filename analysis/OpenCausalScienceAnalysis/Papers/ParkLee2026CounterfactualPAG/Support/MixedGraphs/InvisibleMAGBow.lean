import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.LatentProjection
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MaximalProjectionCompletion

/-! Adding one bow to an invisible arrow of a no-selection MAG.
The visibility witness has the form used in Zhang (2008), Lemma 10. -/

namespace CtfLean.InvisibleMAGBow

open BowDownward LatentProjection MaximalProjectionCompletion

variable {V : Type} {g : Diagram V}

def InvisibleDirectedEdge (g : Diagram V) (a b : V) : Prop :=
  g.directed a b ∧ ∀ s, s ≠ b → ∀ mark internal,
    ColliderPath g (fun x => g.directed x b) s mark a true internal → GraphAdj g s b

private theorem into_is_not_backwards (mag : BaseMAG g) {s p b : V} {mark : Bool}
    (intoP : markedEdge g s mark p true) (pToB : g.directed p b) :
    ¬ g.directed b s := by
  intro backs
  have fromP : Ancestor g.directed p s := .tail (.tail (.refl p) pToB) backs
  rcases intoP with ⟨_, _, fromS⟩ | ⟨_, contradiction, _⟩ | ⟨_, _, pair⟩
  · exact mag.acyclic s p fromS fromP
  · cases contradiction
  · exact (mag.ancestral s p pair).2 fromP

private theorem forwards_after_adjacency (mag : BaseMAG g) {s p b : V} {mark : Bool}
    (intoP : markedEdge g s mark p true) (pToB : g.directed p b) (adjacent : GraphAdj g s b) :
    g.directed s b ∨ Spouses g s b := by
  rcases adjacent with forward | backward | pair
  · exact .inl forward
  · exact (into_is_not_backwards mag intoP pToB backward).elim
  · exact .inr pair

private theorem invisible_walk_gives_adjacency {s a b : V} {first : Bool} {internal : List V}
    (invisible : InvisibleDirectedEdge g a b) (different : s ≠ a) (outside : s ≠ b)
    (walk : ColliderWalk g (fun x => g.directed x b) s first a true internal) : GraphAdj g s b := by
  obtain ⟨left, _, inside, path, _, keepLast⟩ := simplify_collider_walk walk different
  exact invisible.2 s outside left inside (keepLast rfl ▸ path)

/-- A collider path into the source of an invisible arrow either has a
spouse shortcut to the target, or all its interior vertices parent the
target and its first vertex points into that target. -/
theorem invisible_prefix_parents (mag : BaseMAG g) {ok : V → Prop}
    {s a : V} {firstMark finalMark : Bool} {internal : List V}
    (path : ColliderWalk g ok s firstMark a finalMark internal) :
    finalMark = true → s ≠ a → a ∉ internal → ∀ b, InvisibleDirectedEdge g a b →
    s ≠ b → b ∉ internal → (∀ x ∈ internal, ¬ Spouses g x b) →
    ColliderWalk g (fun x => g.directed x b) s firstMark a true internal ∧
      (g.directed s b ∨ Spouses g s b) := by
  induction path with
  | single edge =>
    intro head different _ b invisible outside _ _
    subst head
    have asParents : ColliderWalk g (fun x => g.directed x b) _ _ _ true [] := .single edge
    exact ⟨asParents, forwards_after_adjacency mag edge invisible.1
      (invisible_walk_gives_adjacency invisible different outside asParents)⟩
  | prepend edge _ _ ih =>
    intro head different noReturn b invisible outside noTarget noShortcuts
    have ⟨remaining, parentOrSpouse⟩ := ih head
      (fun same => noReturn (List.mem_cons.mpr (.inl same.symm)))
      (fun present => noReturn (List.mem_cons.mpr (.inr present))) b invisible
      (fun same => noTarget (List.mem_cons.mpr (.inl same.symm)))
      (fun present => noTarget (List.mem_cons.mpr (.inr present)))
      (fun x member => noShortcuts x (List.mem_cons.mpr (.inr member)))
    have parent := parentOrSpouse.resolve_right (noShortcuts _ List.mem_cons_self)
    have asParents := ColliderWalk.prepend edge parent remaining
    exact ⟨asParents, forwards_after_adjacency mag edge parent
      (invisible_walk_gives_adjacency invisible different outside asParents)⟩

#print axioms invisible_prefix_parents

end CtfLean.InvisibleMAGBow
