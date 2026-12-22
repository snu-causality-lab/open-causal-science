import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointBoundaryWitnessPaths
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.RungeTheoremOne

namespace NPAdjustment.JointExcludedBoundary

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts NPAdjustment.SetEndpointAugmentation
open NPAdjustment.JointOutcomeBoundary NPAdjustment.JointAdjustmentCandidates
open NPAdjustment.JointBoundaryPaths NPAdjustment.JointBoundaryWitnessPaths

variable {V : Type}

def excluded (g : Diagram V) (sources : V → Prop) (target v : V) : Prop :=
  allowed g sources target v ∧ ¬ runge g sources target v ∧
    ∃ w, (roots g sources target w ∨ rungeColliders g sources target w) ∧
      (g.bidirected v w ∨ g.bidirected w v)

theorem runge_in_collider_universe {g : Diagram V} {sources selected : V → Prop} {target v : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (member : runge g sources target v) : colliderUniverse g sources target v := by
  rcases (universe_closure_iff irrefl different targetRoot adjusts v).mp (boundary_within member) with
      source | root | inE
  · exact (source_outside_allowed source ((runge_valid irrefl different targetRoot adjusts).1 member)).elim
  · exact (member.1 root).elim
  · exact inE

theorem excluded_not_in_collider_universe {g : Diagram V} {sources selected : V → Prop}
    {target n : V} (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (node : excluded g sources target n) : ¬ colliderUniverse g sources target n := by
  let h := properBackdoor g sources target
  let e := colliderUniverse g sources target
  intro inE
  have toRunge (v : V) (c : rungeColliders g sources target v) : runge g sources target v :=
    (runge_iff_parent_or_collider irrefl different targetRoot adjusts).mpr (.inr (.inl c))
  obtain ⟨allowedN, notRunge, w, root | collider, spouse⟩ := node
  · have ne : n ≠ w := fun equal => root_outside_allowed (equal.symm ▸ root) allowedN
    have path : ColliderPath h e n true w true [] := .single ne (.inr (.inr ⟨rfl, rfl, spouse⟩))
    exact notRunge (toRunge n ⟨inE, w, root, [], path⟩)
  · have ne₁ : n ≠ w := fun equal => notRunge (equal.symm ▸ toRunge w collider)
    obtain ⟨wIn, rootVertex, root, inside, suffix⟩ := collider
    have ne₂ : n ≠ rootVertex := fun equal => root_outside_allowed (equal.symm ▸ root) allowedN
    by_cases appears : n ∈ inside
    · exact notRunge (toRunge n (collider_of_path_interior suffix root n appears))
    · have path : ColliderPath h e n true rootVertex true (w :: inside) :=
        .prepend ne₁ ne₂ appears (.inr (.inr ⟨rfl, rfl, spouse⟩)) wIn suffix
      exact notRunge (toRunge n ⟨inE, rootVertex, root, _, path⟩)

private theorem first_entry_into_roots {g : Diagram V} {causal : V → Prop} {x y : V}
    (route : Ancestor g.directed x y) (notRoot : ¬ causal x) : causal y →
    ∃ u w, ¬ causal u ∧ causal w ∧ Ancestor g.directed x u ∧ g.directed u w := by
  induction route with
  | refl => exact fun root => (notRoot root).elim
  | @tail u w before edge ih =>
    intro root
    by_cases uRoot : causal u
    · exact ih uRoot
    · exact ⟨u, w, uRoot, root, before, edge⟩

theorem ancestors_allowed_reach_source_or_parentCore {g : Diagram V} {sources selected : V → Prop}
    {target x : V} (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (inL : ancestralAllowed g sources target x) :
    let h := properBackdoor g sources target
    ∃ u, (sources u ∨ parentCore g sources target u) ∧ Ancestor h.directed x u := by
  obtain ⟨permitted, v, seed | seed | seed, path⟩ := inL
  · exact ⟨v, .inl seed, path⟩
  · subst v
    have notRoot : ¬ roots g sources target x := fun root => root_outside_allowed root permitted
    obtain ⟨u, w, uNotRoot, wRoot, before, edge⟩ := first_entry_into_roots path notRoot targetRoot
    by_cases uSource : sources u
    · exact ⟨u, .inl uSource, before⟩
    · have within := closure_ancestor_closed (.tail (.refl u) edge) (closure_contains_roots (selected := selected) wRoot)
      have uAllowed := closure_outside_roots_allowed irrefl different adjusts within uSource uNotRoot
      exact ⟨u, .inr ⟨uAllowed, w, wRoot, edge.1⟩, before⟩
  · exact seed.elim

private theorem old_ancestor_closure_eq {g : Diagram V} {sources selected : V → Prop}
    {target d : V} (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) :
    let h := properBackdoor g sources target
    let l := ancestralAllowed g sources target
    let o := runge g sources target
    closure h sources d (Union l (fun v => o v ∧ ¬ l v)) = closure h sources d o := by
  let h := properBackdoor g sources target
  let l := ancestralAllowed g sources target
  let o := runge g sources target
  have leftSide : Subset l (closure h sources d o) := by
    intro v hv
    obtain ⟨u, seed | seed, path⟩ := ancestors_allowed_reach_source_or_parentCore
      irrefl different targetRoot adjusts hv
    · exact ⟨u, .inl seed, path⟩
    · exact ⟨u, .inr (.inr ((runge_iff_parent_or_collider irrefl different targetRoot adjusts).mpr (.inl seed))), path⟩
  have rightSide : Subset o (Union l (fun v => o v ∧ ¬ l v)) := by
    intro v hv
    by_cases here : l v
    · exact .inl here
    · exact .inr ⟨hv, here⟩
  funext v
  apply propext
  constructor
  · apply boundary_ancestor_subset
    intro x hx
    rcases hx with inL | ⟨inO, _⟩
    · exact leftSide inL
    · exact ⟨x, .inr (.inr inO), .refl _⟩
  · exact fun hx => closure_mono rightSide hx

theorem descendant_of_excluded_not_ancestral {g : Diagram V} {sources selected : V → Prop}
    {target n d : V} (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (node : excluded g sources target n)
    (descends : Ancestor (properBackdoor g sources target).directed n d) :
    ¬ closure (properBackdoor g sources target) sources target (fun _ => False) d := by
  intro inside
  have nL : ancestralAllowed g sources target n := ⟨node.1, closure_ancestor_closed descends inside⟩
  exact excluded_not_in_collider_universe irrefl different targetRoot adjusts node
    (ancestral_allowed_subset_universe nL)

private theorem descendant_connected_given_ancestral {g : Diagram V} {sources selected : V → Prop}
    {target n d : V} (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (node : excluded g sources target n)
    (descends : Ancestor (properBackdoor g sources target).directed n d) :
    ∃ a, sources a ∧ MConnected (properBackdoor g sources target)
      (ancestralAllowed g sources target) a d := by
  classical
  let h := properBackdoor g sources target
  let l := ancestralAllowed g sources target
  have nDependent : ∃ a, sources a ∧ MConnected h l a n := by
    apply Classical.byContradiction
    intro none
    apply excluded_not_in_collider_universe irrefl different targetRoot adjusts node
    refine ⟨node.1, .inr ?_⟩
    intro a ha connects
    exact none ⟨a, ha, connects⟩
  obtain ⟨a, ha, connectsN⟩ := nDependent
  have distinct : a ≠ d := fun equal =>
    descendant_of_excluded_not_ancestral irrefl different targetRoot adjusts node descends
      ⟨d, .inl (equal ▸ ha), .refl _⟩
  exact ⟨a, ha, connected_extend_descendant connectsN descends
    (fun v path (selectedV : l v) => descendant_of_excluded_not_ancestral irrefl different targetRoot
      adjusts node path selectedV.2) distinct⟩

theorem excluded_descendant_cannot_be_in_runge {g : Diagram V} {sources selected : V → Prop}
    {target n d : V} (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (node : excluded g sources target n)
    (descends : Ancestor (properBackdoor g sources target).directed n d) :
    ¬ runge g sources target d := by
  intro inO
  have inE := runge_in_collider_universe irrefl different targetRoot adjusts inO
  have notL : ¬ ancestralAllowed g sources target d := fun inL =>
    descendant_of_excluded_not_ancestral irrefl different targetRoot adjusts node descends inL.2
  obtain ⟨a, ha, connects⟩ := descendant_connected_given_ancestral irrefl different
    targetRoot adjusts node descends
  exact (inE.2.resolve_left notL) a ha connects

/-- A joint version of the descendant obstruction. An excluded node and its
proper-back-door descendants remain connected to some treatment given Runge's
set. The proof uses the common set-endpoint ancestor graph because a removed
ancestor may reach a different treatment from the originally connected one. -/
theorem descendant_of_excluded_connected {g : Diagram V} {sources selected : V → Prop}
    {target n d : V} (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (node : excluded g sources target n)
    (descends : Ancestor (properBackdoor g sources target).directed n d) :
    ¬ separated (properBackdoor g sources target) sources d (runge g sources target) := by
  classical
  let h := properBackdoor g sources target
  let l := ancestralAllowed g sources target
  let o := runge g sources target
  let left : V → Prop := fun v => o v ∧ ¬ l v
  let larger := Union l left
  have dNotAnc := descendant_of_excluded_not_ancestral irrefl different targetRoot adjusts node descends
  have dNotSource : ¬ sources d := fun hd => dNotAnc ⟨d, .inl hd, .refl _⟩
  have dNotL : ¬ l d := fun hd => dNotAnc hd.2
  obtain ⟨a, ha, connectsD⟩ := descendant_connected_given_ancestral irrefl different
    targetRoot adjusts node descends
  have leftSeparated : SetSeparated h a left l := by
    intro v hv
    have inE := runge_in_collider_universe irrefl different targetRoot adjusts hv.1
    exact (inE.2.resolve_left hv.2) a ha
  have dNotO : ¬ o d := fun hd => leftSeparated d ⟨hd, dNotL⟩ connectsD
  have dNotLarger : ¬ larger d := fun hd => hd.elim dNotL (fun h => dNotO h.1)
  have noAInLeft : ¬ left a := fun haLeft => source_outside_allowed ha
    ((runge_valid irrefl different targetRoot adjusts).1 haLeft.1)
  have notSepLarge : ¬ separated h sources d larger := by
    intro sep
    have singleton : SetSeparated h a (fun v => v = d) larger := by
      rintro v rfl
      exact sep a ha
    exact graphical_contraction noAInLeft leftSeparated singleton d (.inr rfl) connectsD
  have outsideBig (b : V) (hb : sources b) : ¬ larger b := by
    rintro (inL | ⟨inO, _⟩)
    · exact source_outside_allowed hb inL.1
    · exact source_outside_allowed hb ((runge_valid irrefl different targetRoot adjusts).1 inO)
  have reach : ∃ b, sources b ∧ Reach (avoiding (augment h (closure h sources d larger)) larger) b d := by
    apply Classical.byContradiction
    intro none
    apply notSepLarge
    apply (separated_iff_no_augmented_reach h sources larger d dNotSource dNotLarger outsideBig).mpr
    intro b hb route
    exact none ⟨b, hb, route⟩
  obtain ⟨b, hb, route⟩ := reach
  have same := old_ancestor_closure_eq (d := d) irrefl different targetRoot adjusts
  change closure h sources d larger = closure h sources d o at same
  rw [same] at route
  have outsideO (v : V) (hv : sources v) : ¬ o v := fun inO =>
    source_outside_allowed hv ((runge_valid irrefl different targetRoot adjusts).1 inO)
  intro sep
  apply (separated_iff_no_augmented_reach h sources o d dNotSource dNotO outsideO).mp sep b hb
  apply Reach.inclusion _ route
  rintro x y ⟨hx, hy, edge⟩
  have included (v : V) (inO : o v) : larger v := by
    by_cases inL : l v
    · exact .inl inL
    · exact .inr ⟨inO, inL⟩
  exact ⟨fun h => hx (included x h), fun h => hy (included y h), edge⟩

private theorem heads_are_spouses {g : Diagram V} {x y : V} (edge : markedEdge g x true y true) :
    g.bidirected x y ∨ g.bidirected y x := by
  rcases edge with ⟨impossible, _⟩ | ⟨_, impossible, _⟩ | ⟨_, _, spouses⟩
  · cases impossible
  · cases impossible
  · exact spouses

private theorem collider_path_retained_or_excluded_aux {g : Diagram V} {sources selected : V → Prop}
    {target x w : V} {i o : Bool} {inside : List V} (irrefl : ∀ v, ¬ g.directed v v)
    (different : ¬ sources target) (targetRoot : roots g sources target target)
    (adjusts : valid g sources target selected)
    (path : ColliderPath (properBackdoor g sources target)
      (outside (closure (properBackdoor g sources target) sources target selected)
        (roots g sources target) sources) x i w o inside) :
    let h := properBackdoor g sources target
    let outer := outside (closure h sources target selected) (roots g sources target) sources
    let retained := fun v => outer v ∧ rungeColliders g sources target v
    i = true → o = true → roots g sources target w → outer x →
    (rungeColliders g sources target x ∧ ColliderPath h retained x true w true inside) ∨
      ∃ n rest, outer n ∧ excluded g sources target n ∧ ColliderPath h retained n true w true rest := by
  let h := properBackdoor g sources target
  let outer := outside (closure h sources target selected) (roots g sources target) sources
  let retained := fun v => outer v ∧ rungeColliders g sources target v
  have failure (v u : V) (vOutside : outer v) (notEligible : ¬ colliderUniverse g sources target v)
      (attachment : roots g sources target u ∨ rungeColliders g sources target u)
      (spouses : g.bidirected v u ∨ g.bidirected u v) : excluded g sources target v :=
    ⟨closure_outside_roots_allowed irrefl different adjusts vOutside.1 vOutside.2.2 vOutside.2.1,
      fun inO => notEligible (runge_in_collider_universe irrefl different targetRoot adjusts inO),
      u, attachment, spouses⟩
  dsimp only
  induction path with
  | @single u v first last ne edge =>
    intro firstHead lastHead vRoot uOutside
    subst first
    subst last
    have short : ColliderPath h retained u true v true [] := .single ne edge
    by_cases inE : colliderUniverse g sources target u
    · exact .inl ⟨⟨inE, v, vRoot, [], .single ne edge⟩, short⟩
    · exact .inr ⟨u, [], uOutside, failure u v uOutside inE (.inl vRoot)
        (heads_are_spouses (g := h) edge), short⟩
  | @prepend u v w inner first last ne₁ ne₂ fresh edge atV _ ih =>
    intro firstHead lastHead wRoot uOutside
    subst first
    subst last
    rcases ih rfl rfl wRoot atV with ⟨vColl, tailPath⟩ | excludedSuffix
    · have joined : ColliderPath h retained u true w true (v :: inner) :=
        .prepend ne₁ ne₂ fresh edge ⟨atV, vColl⟩ tailPath
      by_cases inE : colliderUniverse g sources target u
      · exact .inl ⟨⟨inE, w, wRoot, _, collider_weaken joined (fun _ h => h.2.1)⟩, joined⟩
      · exact .inr ⟨u, _, uOutside, failure u v uOutside inE (.inr vColl)
          (heads_are_spouses (g := h) edge), joined⟩
    · exact .inr excludedSuffix

/-- From the outcome end of a collider path in a legal ancestor graph,
either all vertices are eligible or the last ineligible vertex is excluded.
The retained internal vertices still belong to that ancestor graph. -/
theorem collider_path_retained_or_excluded {g : Diagram V} {sources selected : V → Prop}
    {target x w : V} {inside : List V} (irrefl : ∀ v, ¬ g.directed v v)
    (different : ¬ sources target) (targetRoot : roots g sources target target)
    (adjusts : valid g sources target selected) (wRoot : roots g sources target w)
    (path : ColliderPath (properBackdoor g sources target)
      (outside (closure (properBackdoor g sources target) sources target selected)
        (roots g sources target) sources) x true w true inside)
    (xOutside : outside (closure (properBackdoor g sources target) sources target selected)
      (roots g sources target) sources x) :
    let h := properBackdoor g sources target
    let outer := outside (closure h sources target selected) (roots g sources target) sources
    let retained := fun v => outer v ∧ rungeColliders g sources target v
    (rungeColliders g sources target x ∧ ColliderPath h retained x true w true inside) ∨
      ∃ n rest, outer n ∧ excluded g sources target n ∧ ColliderPath h retained n true w true rest :=
  collider_path_retained_or_excluded_aux irrefl different targetRoot adjusts path rfl rfl wRoot xOutside

end NPAdjustment.JointExcludedBoundary

#print axioms NPAdjustment.JointExcludedBoundary.excluded_not_in_collider_universe
#print axioms NPAdjustment.JointExcludedBoundary.descendant_of_excluded_connected
#print axioms NPAdjustment.JointExcludedBoundary.collider_path_retained_or_excluded
