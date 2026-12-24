import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-! Independent clique-scoped primitive roots imply the block independence
used in the current Evidence draft. The root law is stated in event form,
as in FiniteExogenous. -/

namespace CtfLean.ScopedRoots

open WorldTerms FiniteExogenous

universe u v r s w

variable {Var : Type u} {Value : Var → Type v} {Root : Type r}
variable {RootValue : Root → Type s} {graph : Graph Var}

def localModel (scope : Root → Var → Prop)
    (mechanism : (x : Var) → ((root : Subtype (fun i => scope i x)) → RootValue root.val) →
      ResponseTable Value graph x) :
    LocalModel Value ((root : Root) → RootValue root) graph where
  Local x := (root : Subtype (fun i => scope i x)) → RootValue root.val
  project x := restrictBlock (fun i => scope i x)
  mechanism := mechanism

def rootsOf (scope : Root → Var → Prop) (block : Var → Prop) (root : Root) : Prop :=
  ∃ x, block x ∧ scope root x

theorem disjoint_roots_of_nonadjacent (scope : Root → Var → Prop)
    (bidirected : Var → Var → Prop)
    (cliqueScope : ∀ root x y, x ≠ y → scope root x → scope root y → bidirected x y)
    {left right : Var → Prop} (nonadjacent : Nonadjacent bidirected left right) :
    ∀ root, rootsOf scope left root → ¬ rootsOf scope right root := by
  intro root hLeft hRight
  obtain ⟨x, hx, hScopeX⟩ := hLeft
  obtain ⟨y, hy, hScopeY⟩ := hRight
  have distinct : x ≠ y := by
    intro h
    subst y
    exact nonadjacent.1 x hx hy
  exact (nonadjacent.2 x y hx hy).1 (cliqueScope root x y distinct hScopeX hScopeY)

/-- The variables in a block use only the union of the corresponding root scopes. -/
theorem block_independent_of_clique_scoped_roots {Weight : Type w} [Mul Weight]
    (mass : EventMass ((root : Root) → RootValue root) Weight)
    (scope : Root → Var → Prop) (bidirected : Var → Var → Prop)
    (cliqueScope : ∀ root x y, x ≠ y → scope root x → scope root y → bidirected x y)
    (independentRoots : ∀ left right : Root → Prop,
      (∀ root, left root → ¬ right root) →
      Independent mass (restrictBlock left) (restrictBlock right))
    (mechanism : (x : Var) → ((root : Subtype (fun i => scope i x)) → RootValue root.val) →
      ResponseTable Value graph x)
    {left right : Var → Prop} (nonadjacent : Nonadjacent bidirected left right) :
    Independent mass ((localModel scope mechanism).stateBlock left)
      ((localModel scope mechanism).stateBlock right) := by
  let gather (block : Var → Prop)
      (roots : (root : Subtype (rootsOf scope block)) → RootValue root.val)
      (x : Subtype block) (root : Subtype (fun i => scope i x.val)) : RootValue root.val :=
    roots ⟨root.val, ⟨x.val, x.property, root.property⟩⟩
  exact (independentRoots (rootsOf scope left) (rootsOf scope right)
    (disjoint_roots_of_nonadjacent scope bidirected cliqueScope nonadjacent)).map
    (gather left) (gather right)

#print axioms block_independent_of_clique_scoped_roots

end CtfLean.ScopedRoots
