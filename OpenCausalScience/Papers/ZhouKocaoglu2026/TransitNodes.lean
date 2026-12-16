module
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.InducingWitnesses
public import OpenCausalScience.Graph.DirectedMixedGraph

/-! Zhou and Kocaoglu (ICML 2026), Lemma 5.1 and the unique-parent
step of Rule 9. The input is an inducing-path witness in the augmented
ADMG. An exogenous indicator F has arrows only to its targets.
https://proceedings.mlr.press/v306/zhou26s.html -/

namespace OpenCausalScience.Papers.ZhouKocaoglu2026.TransitNodes

open MixedGraph
open LiuEtAl2026MILCS.InducingWitnesses

@[expose] public section

variable {n : Nat}

/-- Every edge out of the indicator is a directed arrow to a target. -/
def Indicator (G : MixedGraph n) (f : Fin n) (targets : Fin n → Bool) : Prop :=
  ∀ x a b, G.edge f a x b = true → a = false ∧ b = true ∧ targets x = true

private theorem indicator_ancestor_eq {G : MixedGraph n} {f u : Fin n}
    {targets : Fin n → Bool} (indicator : Indicator G f targets)
    (path : IsAncestor G u f) : u = f := by
  induction path with
  | conditioned hit => simpa using hit
  | @parent u v edge _ ih =>
    subst v
    have backwards := (G.symmetric u false f true).symm.trans edge
    exact (Bool.false_ne_true (indicator _ _ _ backwards).1.symm).elim

private theorem chain_change_left_endpoint {G : MixedGraph n} {f x y u v : Fin n}
    {targets : Fin n → Bool} (indicator : Indicator G f targets)
    {a b : Bool} {inside : List (Fin n)} (chain : Chain G f y u a inside v b)
    (avoids : f ∉ inside) : Chain G x y u a inside v b := by
  induction chain with
  | edge edge => exact .edge edge
  | @cons _ w _ _ _ rest edge ancestor _ ih =>
    have wNeF : w ≠ f := fun eq => avoids (eq ▸ List.mem_cons_self)
    have toY : IsAncestor G w y :=
      ancestor.resolve_left (fun path => wNeF (indicator_ancestor_eq indicator path))
    exact .cons edge (.inr toY) (ih (fun found => avoids (List.mem_cons_of_mem _ found)))

/-- The first interior vertex is a target ancestor of the non-target
endpoint. The suffix is an inducing path with a head at that target. -/
theorem inducing_path_has_transit {G : MixedGraph n} {f y : Fin n}
    {targets : Fin n → Bool} (indicator : Indicator G f targets)
    (nonTarget : targets y = false) {a b : Bool} (path : InducingPath G f a y b) :
    ∃ x, targets x = true ∧ x ≠ y ∧ IsAncestor G x y ∧ InducingPath G x true y b := by
  obtain ⟨inside, chain, simple⟩ := path
  cases chain with
  | edge edge =>
    exact (Bool.false_ne_true (nonTarget.symm.trans (indicator _ _ _ edge).2.2)).elim
  | @cons _ x _ _ _ rest edge ancestor suffix =>
    obtain ⟨noF, suffixSimple⟩ := List.nodup_cons.mp simple
    have xNeF : x ≠ f := fun eq => noF (eq ▸ List.mem_cons_self)
    have xNeY : x ≠ y := by
      intro eq
      exact (List.nodup_cons.mp suffixSimple).1
        (List.mem_append.mpr (.inr (by simp [eq])))
    have toY : IsAncestor G x y :=
      ancestor.resolve_left (fun p => xNeF (indicator_ancestor_eq indicator p))
    exact ⟨x, (indicator _ _ _ edge).2.2, xNeY, toY,
      rest, chain_change_left_endpoint indicator suffix
        (fun hit => noF (List.mem_cons_of_mem _ (List.mem_append_left _ hit))), suffixSimple⟩

/-- Rule 9's local inference. If X is the only target that can be both
adjacent to Y by an inducing path and an ancestor of Y, then the F–Y
witness forces X to be the transit node. In the source's I-MAG
construction, that adjacency and ancestry give the arrow X→Y. -/
theorem unique_transit_parent {G : MixedGraph n} {f x y : Fin n}
    {targets : Fin n → Bool} (indicator : Indicator G f targets)
    (nonTarget : targets y = false) {a b : Bool} (path : InducingPath G f a y b)
    (unique : ∀ t, targets t = true → IsAncestor G t y → InducingPath G t true y b → t = x) :
    IsAncestor G x y ∧ InducingPath G x true y b := by
  obtain ⟨t, target, _, ancestry, suffix⟩ := inducing_path_has_transit indicator nonTarget path
  have same := unique t target ancestry suffix
  subst t
  exact ⟨ancestry, suffix⟩

/-- Figure 1(b), with vertices ordered F, Z, Y, X, W. -/
def figureOneAugmented : MixedGraph 5 :=
  ofArcs [(0, 1), (0, 3), (1, 2), (2, 3), (2, 4), (3, 4)] [(1, 2), (3, 4)]

theorem figure_one_transit_and_excluded_target :
    Indicator figureOneAugmented 0 (vertices [1, 3]) ∧
    InducingPath figureOneAugmented 0 false 4 true ∧
    figureOneAugmented.mSeparated (· == 1) (· == 4) (vertices [0, 2, 3]) = true := by
  refine ⟨?_, ?_, by cbv⟩
  · unfold Indicator
    decide +kernel
  · have ancestry : IsAncestor figureOneAugmented 3 4 :=
      .parent (v := 4) (by decide) (.conditioned (by decide))
    exact ⟨[3], .cons (by decide) (.inr ancestry) (.edge (by decide)), by decide⟩

/-- Figure 1(e), from the adjacency constraints shared by every
compatible realization. Z is the other target and has no inducing
adjacency to W. The compelled X→W mark is a MAG mark. -/
theorem figure_one_compelled_orientation {G : MixedGraph 5} {a b : Bool}
    (indicator : Indicator G 0 (vertices [1, 3]))
    (fw : InducingPath G 0 a 4 b) (zw : ¬ InducingPath G 1 true 4 b) :
    IsAncestor G 3 4 ∧ InducingPath G 3 true 4 b := by
  apply unique_transit_parent indicator (by decide) fw
  intro t target _ suffix
  have alternatives : t = 1 ∨ t = 3 := by
    simpa [vertices, List.contains_iff_mem] using target
  rcases alternatives with same | same
  · subst t
    exact (zw suffix).elim
  · exact same

end
end OpenCausalScience.Papers.ZhouKocaoglu2026.TransitNodes
