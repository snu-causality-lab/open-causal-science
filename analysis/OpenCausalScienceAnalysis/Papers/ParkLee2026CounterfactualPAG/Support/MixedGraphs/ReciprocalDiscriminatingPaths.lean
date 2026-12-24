import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DiscriminatingIntervalOrder

/-! The graph obstruction to reciprocal discriminating sections,
following Ali–Richardson–Spirtes (2009), Corollary 3.17. -/

namespace CtfLean.ReciprocalDiscriminatingPaths

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension
open MSeparation LEGMarkSelection LEGMarkEquivalence

variable {V : Type} {g : Diagram V}

theorem discriminating_interior_parent {source prev center endpoint x : V} {earlier : List V}
    (path : Discriminates g source prev center endpoint earlier)
    (member : x ∈ earlier ++ [prev]) : g.directed x endpoint := by
  obtain ⟨i, j, route⟩ := path.route
  obtain ⟨_, _, _, _, _, _, condition, _⟩ := route.split member
  exact condition.2.2

private theorem arriving_head_of_mark {x y : V} {i j : Bool}
    (mag : BaseMAG g) (edge : markedEdge g x i y j) (head : HeadInto g x y) :
    j = true := by
  rcases edge with ⟨_, equal, _⟩ | ⟨_, _, reverse⟩ | ⟨_, equal, _⟩
  · exact equal
  · apply False.elim
    rcases head with direct | spouse
    · exact mag.acyclic y x reverse (.tail (.refl x) direct)
    · exact (mag.ancestral x y spouse).2 (.tail (.refl y) reverse)
  · exact equal

private theorem final_head_of_discriminating_route {source prev center endpoint : V} {earlier : List V}
    (mag : BaseMAG g) {i j : Bool}
    (route : MixedWalk g (ParentCollider g endpoint) source i center j (earlier ++ [prev]))
    (head : HeadInto g prev center) : j = true := by
  induction earlier generalizing source i with
  | nil =>
    cases route with
    | prepend _ _ rest =>
      cases rest with
      | edge last => exact arriving_head_of_mark mag last head
  | cons _ _ ih =>
    cases route with
    | prepend _ _ rest => exact ih rest

private theorem parent_colliders_form_inducing_prefix {source endpoint s t : V} {i j : Bool}
    {inside : List V} (route : MixedWalk g (ParentCollider g endpoint) s i t j inside) :
    ColliderWalk g (EndpointAncestor g source endpoint) s i t j inside := by
  induction route with
  | edge e => exact .single e
  | prepend e parent _ ih =>
    obtain ⟨rfl, rfl, step⟩ := parent
    exact .prepend e (.inr (.tail (.refl _) step)) ih

/-- A discriminated collider cannot be a parent of the source of its
discriminating path. That parent arrow would make the entire path inducing. -/
theorem discriminated_collider_not_parent_of_source (mag : BaseMAG g)
    {source prev center endpoint : V} {earlier : List V}
    (path : Discriminates g source prev center endpoint earlier)
    (collider : TripleCollider g prev center endpoint) :
    ¬ g.directed center source := by
  intro arrow
  obtain ⟨i, j, route⟩ := path.route
  have enters := final_head_of_discriminating_route mag route collider.1
  subst j
  have sourceDistinct : source ≠ endpoint := by
    intro same
    exact (List.nodup_cons.mp path.simple).1
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton.mpr same))))
  have initial := parent_colliders_form_inducing_prefix (source := source) route
  have edge : ∃ mark, markedEdge g center true endpoint mark := by
    rcases collider.2 with backward | spouse
    · exact ⟨false, .inr (.inl ⟨rfl, rfl, backward⟩)⟩
    · exact ⟨true, .inr (.inr ⟨rfl, rfl, spouse.elim Or.inr Or.inl⟩)⟩
  obtain ⟨mark, final⟩ := edge
  have joined := initial.join rfl (Or.inl (.tail (.refl center) arrow)) (.single final)
  obtain ⟨start, last, inside, inducing, _, _⟩ := simplify_collider_walk joined sourceDistinct
  exact path.nonadjacent (mag.maximal source endpoint ⟨start, last, inside, inducing⟩)

/-- The ancestral-graph contradiction for two oppositely oriented
sections with each discriminated center inside the other's parent run.
The interval positions imply the two endpoint cases as shown in Fig. 8. -/
theorem reciprocal_discriminating_sections_impossible (mag : BaseMAG g)
    {source₁ prev₁ center₁ endpoint₁ source₂ prev₂ center₂ endpoint₂ : V}
    {earlier₁ earlier₂ : List V}
    (first : Discriminates g source₁ prev₁ center₁ endpoint₁ earlier₁)
    (second : Discriminates g source₂ prev₂ center₂ endpoint₂ earlier₂)
    (firstCollider : TripleCollider g prev₁ center₁ endpoint₁)
    (secondCollider : TripleCollider g prev₂ center₂ endpoint₂)
    (firstCenterOccurs : center₁ ∈ earlier₂ ++ [prev₂])
    (secondCenterOccurs : center₂ ∈ earlier₁ ++ [prev₁])
    (firstEndpoint : endpoint₁ = source₂ ∨ endpoint₁ ∈ earlier₂ ++ [prev₂])
    (secondEndpoint : endpoint₂ = source₁ ∨ endpoint₂ ∈ earlier₁ ++ [prev₁]) : False := by
  rcases firstEndpoint with same₁ | internal₁
  · subst endpoint₁
    exact discriminated_collider_not_parent_of_source mag second secondCollider
      (discriminating_interior_parent first secondCenterOccurs)
  rcases secondEndpoint with same₂ | internal₂
  · subst endpoint₂
    exact discriminated_collider_not_parent_of_source mag first firstCollider
      (discriminating_interior_parent second firstCenterOccurs)
  have one := discriminating_interior_parent second internal₁
  have two := discriminating_interior_parent first internal₂
  exact mag.acyclic endpoint₁ endpoint₂ one (.tail (.refl endpoint₂) two)

#print axioms discriminated_collider_not_parent_of_source
#print axioms reciprocal_discriminating_sections_impossible

end CtfLean.ReciprocalDiscriminatingPaths
