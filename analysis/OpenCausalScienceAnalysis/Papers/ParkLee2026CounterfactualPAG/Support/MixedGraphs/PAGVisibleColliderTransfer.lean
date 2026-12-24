import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantParentFollowing

/-! A visibility witness with an invariant first arrowhead and invariant
spouses has invariant parent incidences along its collider path. This
is the discriminating-path argument in Perković et al., Lemma 48. -/

namespace CtfLean.PAGVisibleColliderTransfer

open BowDownward LatentProjection MSeparation LEGMarkEquivalence
open LoyalMAGCompletion InvariantMarkBalance InvariantParentFollowing InvariantDiscriminatingPrefix

variable {V : Type} {base : Diagram V}

def InvariantVisibility (base : Diagram V) (source target : V) : Prop :=
  InvariantTail base source target ∧
    ∃ d internal, (d :: (internal ++ [source, target])).Nodup ∧
      ¬ GraphAdj base d target ∧ InvariantParentColliderPrefix base target d internal source

theorem marked_into {s t : V} {first : Bool} (edge : markedEdge base s first t true) :
    HeadInto base s t := by
  rcases edge with ⟨_, _, arrow⟩ | ⟨_, impossible, _⟩ | ⟨_, _, pair⟩
  · exact .inl arrow
  · cases impossible
  · exact .inr pair

theorem marked_spouses {s t : V} (edge : markedEdge base s true t true) : Spouses base s t := by
  rcases edge with ⟨impossible, _, _⟩ | ⟨_, impossible, _⟩ | ⟨_, _, pair⟩
  · cases impossible
  · cases impossible
  · exact pair

private theorem no_head_against_arrow (mag : BaseMAG base) {x y : V} (arrow : base.directed x y) :
    ¬ InvariantHead base y x := by
  intro invariant
  rcases invariant base mag (fun _ _ _ _ _ _ => Iff.rfl) with reverse | pair
  · exact mag.acyclic x y arrow (.tail (.refl y) reverse)
  · exact (mag.ancestral y x pair).2 (.tail (.refl x) arrow)

private theorem no_directed_loop (mag : BaseMAG base) {x y : V} (arrow : base.directed x y) : x ≠ y := by
  intro same
  subst y
  exact mag.acyclic x x arrow (.refl x)

private theorem collider_vertices {ok : V → Prop} {s t : V} {first last : Bool} {inside : List V}
    (path : ColliderPath base ok s first t last inside) :
    (s :: (inside ++ [t])).Nodup ∧ ∀ x ∈ inside, ok x := by
  induction path with
  | single distinct _ =>
    exact ⟨List.nodup_cons.mpr ⟨fun member => distinct (List.mem_singleton.mp member), by simp⟩,
      fun _ member => (List.not_mem_nil member).elim⟩
  | prepend unequal distinct absent _ admitted _ ih =>
    refine ⟨List.nodup_cons.mpr ⟨?_, ih.1⟩, ?_⟩
    · intro present
      rcases List.mem_cons.mp present with same | later
      · exact unequal same
      · rcases List.mem_append.mp later with inMiddle | inLast
        · exact absent inMiddle
        · exact distinct (List.mem_singleton.mp inLast)
    · intro x present
      rcases List.mem_cons.mp present with rfl | later
      · exact admitted
      · exact ih.2 x later

private theorem append_target_is_simple (mag : BaseMAG base) {d x y : V} {first : Bool} {inside : List V}
    (arrow : base.directed x y) (different : d ≠ y)
    (path : ColliderPath base (fun v => base.directed v y) d first x true inside) :
    (d :: (inside ++ [x, y])).Nodup := by
  have support := collider_vertices path
  have contract : (d :: (inside ++ [x, y])) = (d :: (inside ++ [x])) ++ [y] := by
    simp [List.append_assoc]
  rw [contract, List.nodup_append]
  refine ⟨support.1, by simp, ?_⟩
  intro v before final after equal
  have atTarget : final = y := List.mem_singleton.mp after
  subst final v
  rcases List.mem_cons.mp before with isSource | rest
  · exact different isSource.symm
  · rcases List.mem_append.mp rest with insidePath | isOut
    · exact no_directed_loop mag (support.2 y insidePath) rfl
    · exact no_directed_loop mag arrow (List.mem_singleton.mp isOut).symm

private theorem keep_terminal_vertex {d p q x y : V} {before after : List V}
    (whole : (d :: (before ++ p :: q :: after ++ [x, y])).Nodup) :
    (d :: (before ++ [p,q,y])).Nodup := by
  have tailList : List.Sublist [y] (after ++ [x,y]) := List.singleton_sublist.mpr (by simp)
  have restrict : List.Sublist (d :: (before ++ [p,q,y])) (d :: (before ++ p :: q :: after ++ [x,y])) := by
    have extend := (List.Sublist.refl (d :: (before ++ [p,q]))).append tailList
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using extend
  exact whole.sublist restrict

private theorem extend_invariant_parent_run (mag : BaseMAG base)
    (invariantSpouses : ∀ p q, Spouses base p q → InvariantHead base p q ∧ InvariantHead base q p)
    {d x y p : V} (lastParents : base.directed x y) (nonadjacent : ¬ GraphAdj base d y)
    {firstMark lastMark : Bool} {remaining : List V}
    (path : ColliderPath base (fun v => base.directed v y) p firstMark x lastMark remaining) :
    firstMark = true → lastMark = true → ∀ before,
    InvariantParentColliderPrefix base y d before p → InvariantTail base p y →
    (d :: (before ++ p :: remaining ++ [x,y])).Nodup →
    InvariantTail base x y ∧ InvariantParentColliderPrefix base y d (before ++ p :: remaining) x := by
  induction path with
  | single _ last =>
    intro first tail before initial parent simple
    subst first tail
    have heads := invariantSpouses _ _ (marked_spouses last)
    have prefixRoute := InvariantParentFollowing.InvariantParentColliderPrefix.add_final_spouse initial parent heads.1 heads.2
    have tail := invariant_parent_run_forces_next_parent mag prefixRoute
      (by simpa only [List.append_assoc, List.singleton_append, List.nil_append] using simple) nonadjacent
      (.inl lastParents) (no_head_against_arrow mag lastParents)
    exact ⟨tail, prefixRoute⟩
  | prepend _ _ _ step pending _ ih =>
    intro first last before initial parent simple
    subst first
    have heads := invariantSpouses _ _ (marked_spouses step)
    have prefixRoute := InvariantParentFollowing.InvariantParentColliderPrefix.add_final_spouse initial parent heads.1 heads.2
    have parentNext := invariant_parent_run_forces_next_parent mag prefixRoute
      (keep_terminal_vertex simple) nonadjacent (.inl pending) (no_head_against_arrow mag pending)
    have tail := ih lastParents rfl last (before ++ [_]) prefixRoute parentNext (by
      simpa only [List.append_assoc, List.singleton_append, List.nil_append] using simple)
    simpa only [List.append_assoc, List.singleton_append, List.nil_append] using tail

/-- Once the first arrowhead is shared by the class, all the parent
conditions in the visible path follow by class-wide discrimination. -/
theorem invariant_visibility_of_first_invariant_head (mag : BaseMAG base)
    (invariantSpouses : ∀ p q, Spouses base p q → InvariantHead base p q ∧ InvariantHead base q p)
    {d x y : V} (arrow : base.directed x y) (different : d ≠ y) (nonadjacent : ¬ GraphAdj base d y)
    {first : Bool} {inside : List V}
    (witness : ColliderPath base (fun v => base.directed v y) d first x true inside)
    (starts : InvariantHead base d (inside.headD x)) : InvariantVisibility base x y := by
  have simple := append_target_is_simple mag arrow different witness
  cases witness with
  | single _ _ =>
    have forward := unshielded_invariant_arrival_forces_first_parent mag different nonadjacent starts
      (.inl arrow) (no_head_against_arrow mag arrow)
    exact ⟨forward, d, [], simple, nonadjacent, .edge starts⟩
  | prepend _ _ _ _ firstParent rest =>
    have sharedParent := unshielded_invariant_arrival_forces_first_parent mag different nonadjacent starts
      (.inl firstParent) (no_head_against_arrow mag firstParent)
    have shared := extend_invariant_parent_run mag invariantSpouses arrow nonadjacent rest rfl rfl []
      (.edge starts) sharedParent simple
    exact ⟨shared.1, d, _, simple, nonadjacent, shared.2⟩

#print axioms invariant_visibility_of_first_invariant_head

end CtfLean.PAGVisibleColliderTransfer
