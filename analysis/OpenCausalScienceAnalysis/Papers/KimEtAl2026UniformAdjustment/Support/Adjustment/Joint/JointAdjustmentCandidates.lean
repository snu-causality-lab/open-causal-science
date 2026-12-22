import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointOutcomeBoundary

namespace NPAdjustment.JointAdjustmentCandidates

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open CtfLean.MActiveWalks NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary

variable {V : Type}

theorem ancestral_allowed_valid {g : Diagram V} {sources selected : V → Prop} {target : V}
    (different : ¬ sources target) (targetRoot : roots g sources target target)
    (adjusts : valid g sources target selected) : valid g sources target (ancestralAllowed g sources target) := by
  apply (JointCanonicalAdjustment.has_valid_extension_iff_completion
    (properBackdoor g sources target) sources (allowed g sources target) (fun _ => False) target different
    (root_outside_allowed targetRoot) (fun _ => source_outside_allowed) (fun {_} no => no.elim)).mp
  exact ⟨selected, adjusts, fun {_} no => no.elim⟩

theorem ancestral_allowed_subset_universe {g : Diagram V} {sources : V → Prop} {target : V} :
    Subset (ancestralAllowed g sources target) (colliderUniverse g sources target) :=
  fun {_} hz => ⟨hz.1, .inl hz⟩

theorem collider_universe_valid {g : Diagram V} {sources selected : V → Prop} {target : V}
    (different : ¬ sources target) (targetRoot : roots g sources target target)
    (adjusts : valid g sources target selected) : valid g sources target (colliderUniverse g sources target) := by
  let h := properBackdoor g sources target
  let l := ancestralAllowed g sources target
  let e := colliderUniverse g sources target
  let extra : V → Prop := fun v => v = target ∨ (e v ∧ ¬ l v)
  have lValid := ancestral_allowed_valid different targetRoot adjusts
  refine ⟨fun {_} hz => hz.1, ?_⟩
  intro a ha connected
  obtain ⟨i, _, _, walk, _⟩ := connected
  have together : ∀ v, e v → l v ∨ extra v := by
    intro v hv
    by_cases hL : l v
    · exact .inl hL
    · exact .inr (.inr ⟨hv, hL⟩)
  obtain ⟨q, hq, last, inside, smaller⟩ := weak_union_walk (g := h) (condition := l)
    (target := extra) (enlarged := e) (fun _ hv => ancestral_allowed_subset_universe hv) together walk (.inl rfl)
  rcases hq with isTarget | ⟨inE, notL⟩
  · subst q
    have ne : a ≠ target := fun equal => different (equal ▸ ha)
    exact lValid.2 a ha ((active_walk_iff_mconnected h l _ _ ne).mp ⟨i, last, inside, smaller⟩)
  · have ne : a ≠ q := fun equal => source_outside_allowed (equal ▸ ha) inE.1
    exact (inE.2.resolve_left notL) a ha
      ((active_walk_iff_mconnected h l _ _ ne).mp ⟨i, last, inside, smaller⟩)

theorem runge_valid {g : Diagram V} {sources selected : V → Prop} {target : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) :
    valid g sources target (runge g sources target) :=
  boundary_of_valid_is_valid irrefl different targetRoot (collider_universe_valid different targetRoot adjusts)

theorem ssr_valid {g : Diagram V} {sources selected : V → Prop} {target : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) :
    valid g sources target (ssr g sources target) := by
  have result := boundary_of_valid_is_valid irrefl different targetRoot
    (ancestral_allowed_valid different targetRoot adjusts)
  change valid g sources target (boundary (properBackdoor g sources target)
    (closure (properBackdoor g sources target) sources target (ancestralAllowed g sources target))
    (roots g sources target)) at result
  unfold ancestralAllowed at result
  rw [JointCanonicalAdjustment.completion_closure (fun {_} no => no.elim)] at result
  exact result

theorem ssr_subset_runge (g : Diagram V) (sources : V → Prop) (target : V) :
    Subset (ssr g sources target) (runge g sources target) :=
  boundary_mono (closure_mono (fun {_} no => no.elim))

/-- Every SSR vertex outside a valid adjustment set is separated from the
treatment set given that adjustment set. -/
theorem ssr_safely_addable {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (inSSR : ssr g sources target x) (notSelected : ¬ selected x) :
    separated (properBackdoor g sources target) sources x selected := by
  let h := properBackdoor g sources target
  let within := closure h sources target selected
  intro a ha connects
  have xAllowed := (ssr_valid irrefl different targetRoot adjusts).1 inSSR
  have withoutA : ¬ selected a := fun hz => source_outside_allowed ha (adjusts.1 hz)
  have aDifferent : a ≠ x := fun equal => source_outside_allowed (equal ▸ ha) xAllowed
  have baseline : Subset (closure h sources target (fun _ => False)) within :=
    closure_mono (fun {_} no => no.elim)
  have inLarge : boundary h within (roots g sources target) x := boundary_mono baseline inSSR
  have xWithin := boundary_within inLarge
  have inclusion : Subset (AncestorClosure h a x selected) within := by
    rintro u ⟨v, seed | seed | seed, reaches⟩
    · exact ⟨v, .inl (seed.symm ▸ ha), reaches⟩
    · subst v
      exact closure_ancestor_closed reaches xWithin
    · exact ⟨v, .inr (.inr seed), reaches⟩
  have reachesX : Reach (avoiding (augment h within) selected) a x := by
    apply Reach.inclusion _ ((augmented_characterization h a x selected aDifferent withoutA notSelected).mp connects)
    rintro u v ⟨hu, hv, edge⟩
    exact ⟨hu, hv, augment_mono inclusion edge⟩
  obtain ⟨_, w, wRoot, adj⟩ := inLarge
  have full : Reach (avoiding (augment h within) selected) a w :=
    .step reachesX (.inr ⟨fun hz => root_outside_allowed wRoot (adjusts.1 hz), notSelected, adj⟩)
  exact no_augmented_reach_to_root irrefl different adjusts targetRoot ha wRoot full

private theorem allowed_parent_of_allowed {g : Diagram V} {sources : V → Prop} {target x v : V}
    (arrow : (properBackdoor g sources target).directed x v)
    (noSource : ¬ sources x) (permitted : allowed g sources target v) : allowed g sources target x := by
  rintro (source | ⟨w, root, path⟩)
  · exact noSource source
  · exact permitted (.inr ⟨w, root, .tail path arrow.1⟩)

theorem collider_universe_parent {g : Diagram V} {sources : V → Prop} {target x v : V}
    (arrow : (properBackdoor g sources target).directed x v)
    (hv : colliderUniverse g sources target v) : sources x ∨ colliderUniverse g sources target x := by
  let h := properBackdoor g sources target
  let l := ancestralAllowed g sources target
  by_cases fromSource : sources x
  · exact .inl fromSource
  · have xAllowed := allowed_parent_of_allowed arrow fromSource hv.1
    apply Or.inr
    refine ⟨xAllowed, ?_⟩
    by_cases xAncestral : l x
    · exact .inl xAncestral
    · apply Or.inr
      have vNotAncestral : ¬ l v := fun belongs => xAncestral ⟨xAllowed,
        closure_ancestor_closed (.tail (.refl x) arrow) belongs.2⟩
      intro a ha connected
      obtain ⟨i, o, inside, walk, _⟩ := connected
      have separateV := hv.2.resolve_left vNotAncestral
      have different : a ≠ v := fun equal => source_outside_allowed (equal ▸ ha) hv.1
      let last : MixedWalk h (ActiveAt h l) x false v true [] := .edge (.inl ⟨rfl, rfl, arrow⟩)
      have turn : ActiveAt h l x o false := by
        constructor
        · intro impossible
          cases impossible.2
        · exact fun _ => xAncestral
      apply separateV a ha
      apply (active_walk_iff_mconnected h l a v different).mp
      exact ⟨i, true, _, walk.join turn last⟩

private theorem ancestors_of_universe {g : Diagram V} {sources : V → Prop} {target x v : V}
    (route : Ancestor (properBackdoor g sources target).directed x v)
    (member : colliderUniverse g sources target v) :
    closure (properBackdoor g sources target) sources target (fun _ => False) x ∨
      colliderUniverse g sources target x := by
  induction route with
  | refl => exact .inr member
  | @tail u v before arrow ih =>
    rcases collider_universe_parent arrow member with source | earlier
    · exact .inl ⟨u, .inl source, before⟩
    · exact ih earlier

/-- The ancestor graph of the collider universe consists of the sources, the
proper causal vertices, and the collider universe itself. -/
theorem universe_closure_iff {g : Diagram V} {sources selected : V → Prop} {target : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) (v : V) :
    let h := properBackdoor g sources target
    closure h sources target (colliderUniverse g sources target) v ↔
      sources v ∨ roots g sources target v ∨ colliderUniverse g sources target v := by
  let h := properBackdoor g sources target
  let e := colliderUniverse g sources target
  let empty : V → Prop := fun _ => False
  have eValid := collider_universe_valid different targetRoot adjusts
  have basic : Subset (closure h sources target empty) (closure h sources target e) :=
    closure_mono (fun {_} no => no.elim)
  constructor
  · rintro ⟨u, seed | seed | seed, route⟩
    · have ancestral : closure h sources target empty v := ⟨u, .inl seed, route⟩
      by_cases fromSource : sources v
      · exact .inl fromSource
      · by_cases root : roots g sources target v
        · exact .inr (.inl root)
        · exact .inr (.inr (ancestral_allowed_subset_universe
            ⟨closure_outside_roots_allowed irrefl different eValid (basic ancestral) fromSource root, ancestral⟩))
    · have ancestral : closure h sources target empty v := ⟨u, .inr (.inl seed), route⟩
      by_cases fromSource : sources v
      · exact .inl fromSource
      · by_cases root : roots g sources target v
        · exact .inr (.inl root)
        · exact .inr (.inr (ancestral_allowed_subset_universe
            ⟨closure_outside_roots_allowed irrefl different eValid (basic ancestral) fromSource root, ancestral⟩))
    · rcases ancestors_of_universe route seed with ancestral | member
      · by_cases fromSource : sources v
        · exact .inl fromSource
        · by_cases root : roots g sources target v
          · exact .inr (.inl root)
          · exact .inr (.inr (ancestral_allowed_subset_universe
              ⟨closure_outside_roots_allowed irrefl different eValid (basic ancestral) fromSource root, ancestral⟩))
      · exact .inr (.inr member)
  · rintro (source | root | member)
    · exact ⟨v, .inl source, .refl _⟩
    · exact closure_contains_roots root
    · exact ⟨v, .inr (.inr member), .refl _⟩

end NPAdjustment.JointAdjustmentCandidates

#print axioms NPAdjustment.JointAdjustmentCandidates.runge_valid
#print axioms NPAdjustment.JointAdjustmentCandidates.ssr_safely_addable
#print axioms NPAdjustment.JointAdjustmentCandidates.universe_closure_iff
