import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointBoundaryWitnessPaths
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointGraphMoves
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointBackdoorAdapter

/-! Condition I blocks the first excluded collider on an outcome boundary. -/

namespace NPAdjustment.JointConditionI

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary
open NPAdjustment.JointAdjustmentCandidates NPAdjustment.JointBoundaryPaths
open NPAdjustment.JointBoundaryWitnessPaths NPAdjustment.JointGraphMoves

variable {V : Type}

def excluded (g : Diagram V) (A : V → Prop) (y n : V) : Prop :=
  allowed g A y n ∧ ¬ runge g A y n ∧
    ∃ w, (roots g A y w ∨ rungeColliders g A y w) ∧ (g.bidirected n w ∨ g.bidirected w n)

def passes (g : Diagram V) (A : V → Prop) (y : V) : Prop :=
  ¬ ∃ (n w : V) (inside : List V) (Z : V → Prop),
    excluded g A y n ∧ roots g A y w ∧
    ColliderPath (properBackdoor g A y) (rungeColliders g A y) n true w true inside ∧
    valid g A y Z ∧ Z n ∧ ∀ u ∈ inside, Z u

private theorem refine_path {h : Diagram V} {old new : V → Prop} {s t : V}
    {i o : Bool} {inside : List V} (p : ColliderPath h old s i t o inside)
    (every : ∀ v ∈ inside, new v) : ColliderPath h new s i t o inside := by
  induction p with
  | single ne edge => exact .single ne edge
  | prepend ne₁ ne₂ fresh edge _ _ ih =>
    exact .prepend ne₁ ne₂ fresh edge (every _ List.mem_cons_self)
      (ih (fun v member => every v (List.mem_cons_of_mem _ member)))

private theorem last_ineligible {h : Diagram V} {outer eligible : V → Prop} {s t : V}
    {i o : Bool} {inside : List V} (p : ColliderPath h outer s i t o inside) :
    ColliderPath h (fun v => outer v ∧ eligible v) s i t o inside ∨
      ∃ n rest, outer n ∧ ¬ eligible n ∧
        ColliderPath h (fun v => outer v ∧ eligible v) n true t o rest := by
  classical
  induction p with
  | single ne edge => exact .inl (.single ne edge)
  | @prepend x u y inner i o ne₁ ne₂ fresh mark atU _ ih =>
    rcases ih with retained | found
    · by_cases good : eligible u
      · exact .inl (.prepend ne₁ ne₂ fresh mark ⟨atU, good⟩ retained)
      · exact .inr ⟨u, inner, atU, good, retained⟩
    · exact .inr found

private theorem head_head {h : Diagram V} {s t : V}
    (mark : markedEdge h s true t true) : h.bidirected s t ∨ h.bidirected t s := by
  rcases mark with ⟨bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bi⟩
  · cases bad
  · cases bad
  · exact bi

theorem runge_subset_universe {g : Diagram V} {A Z : V → Prop} {y : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ A y)
    (targetRoot : roots g A y y) (validZ : valid g A y Z) :
    Subset (runge g A y) (colliderUniverse g A y) := by
  intro v h
  have ok := (runge_valid irrefl different targetRoot validZ).1 h
  rcases (universe_closure_iff irrefl different targetRoot validZ v).mp
      (boundary_within h) with source | root | inUniverse
  · exact (source_outside_allowed source ok).elim
  · exact (root_outside_allowed root ok).elim
  · exact inUniverse

theorem add_ancestor_valid {g : Diagram V} {A Z : V → Prop} {y q : V}
    (different : ¬ A y) (targetRoot : roots g A y y) (validZ : valid g A y Z)
    (permitted : allowed g A y q)
    (within : closure (properBackdoor g A y) A y Z q) :
    valid g A y (Union Z (One q)) := by
  let h := properBackdoor g A y
  let wider := Union Z (One q)
  have widerAllowed : Subset wider (allowed g A y) := by
    rintro v (z | same)
    · exact validZ.1 z
    · change v = q at same
      exact same.symm ▸ permitted
  refine ⟨widerAllowed, (separated_iff_no_augmented_reach h A wider y different
    (fun hy => root_outside_allowed targetRoot (widerAllowed hy))
    (fun a ha hz => source_outside_allowed ha (widerAllowed hz))).mpr ?_⟩
  intro a ha connects
  have inc : Subset (closure h A y wider) (closure h A y Z) :=
    boundary_ancestor_subset (by
      rintro v (member | same)
      · exact ⟨v, .inr (.inr member), .refl _⟩
      · change v = q at same
        exact same.symm ▸ within)
  have smaller : Reach (avoiding (augment h (closure h A y Z)) Z) a y := by
    apply Reach.inclusion _ connects
    rintro s t ⟨hs, ht, edge⟩
    exact ⟨fun hz => hs (.inl hz), fun hz => ht (.inl hz), augment_mono inc edge⟩
  exact (separated_iff_no_augmented_reach h A Z y different
    (fun hz => root_outside_allowed targetRoot (validZ.1 hz))
    (fun b hb hz => source_outside_allowed hb (validZ.1 hz))).mp validZ.2 a ha smaller



/-- A candidate-excluded collider in the enlarged ancestor graph gives an
actual valid witness violating Condition I. -/
theorem all_boundary_colliders_in_candidate {g : Diagram V} {A Z : V → Prop} {y : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ A y)
    (targetRoot : roots g A y y) (validZ : valid g A y Z) (condition : passes g A y) :
    let h := properBackdoor g A y
    let O := runge g A y
    let plus := enlarged h A O Z
    Subset (colliders h (closure h A y plus) (roots g A y) A) (rungeColliders g A y) := by
  classical
  dsimp only
  let h := properBackdoor g A y
  let O := runge g A y
  let E := colliderUniverse g A y
  let W := roots g A y
  let outer := outside (closure h A y (enlarged h A O Z)) W A
  let plus := enlarged h A O Z
  have oValid := runge_valid irrefl different targetRoot validZ
  have plusValid := valid_enlarged targetRoot oValid.1 validZ
  intro x member
  obtain ⟨xOut, w, wRoot, inside, fromX⟩ := member
  apply Classical.byContradiction
  intro notCollider
  have late : ∃ n rest, outer n ∧ ¬ E n ∧
      ColliderPath h (fun v => outer v ∧ E v) n true w true rest := by
    rcases last_ineligible (eligible := E) fromX with full | later
    · refine ⟨x, inside, xOut, ?_, full⟩
      intro eligible
      exact notCollider ⟨eligible, w, wRoot, inside, collider_weaken full (fun _ hm => hm.2)⟩
    · exact later
  obtain ⟨n, rest, nOut, nNotE, suffix⟩ := late
  have nAllowed := closure_outside_roots_allowed irrefl different plusValid nOut.1 nOut.2.2 nOut.2.1
  have nExcluded : excluded g A y n := by
    refine ⟨nAllowed, fun selected => nNotE (runge_subset_universe irrefl different targetRoot validZ selected), ?_⟩
    cases suffix with
    | single _ mark =>
      exact ⟨w, .inl wRoot, head_head (h := h) mark⟩
    | @prepend _ u _ inner _ _ _ _ _ mark atU p =>
      exact ⟨u, .inr ⟨atU.2, w, wRoot, inner, collider_weaken p (fun _ v => v.2)⟩,
        head_head (h := h) mark⟩
  have ePath := collider_weaken suffix (fun _ hm => hm.2)
  have allColliders (v : V) (hv : v ∈ rest) : rungeColliders g A y v :=
    collider_of_path_interior ePath wRoot v hv
  have allSelected (v : V) (hv : v ∈ rest) : plus v := by
    have inO := (runge_iff_parent_or_collider irrefl different targetRoot validZ).mpr
      (.inr (.inl (allColliders v hv)))
    apply Classical.byContradiction
    intro missing
    obtain ⟨vOut, w', root, inner, small⟩ := collider_of_path_interior suffix wRoot v hv
    have vWithin := vOut.1.1
    have wWithin := closure_contains_roots (selected := plus) root
    have edge : augment h (closure h A y plus) v w' :=
      ⟨vWithin, wWithin, true, true, inner, collider_weaken small (fun _ m => m.1.1)⟩
    have reach : Reach (avoiding (augment h (closure h A y plus)) plus) y v :=
      .step (root_reaches_outcome irrefl plusValid root).reverse
        (.inr ⟨missing, fun hz => root_outside_allowed root (plusValid.1 hz), edge⟩)
    exact missing_candidate_off_outcome_side different targetRoot oValid.1 validZ inO missing reach
  let widened := Union plus (One n)
  have widenedValid := add_ancestor_valid different targetRoot plusValid nAllowed nOut.1
  have witnessPath : ColliderPath h (rungeColliders g A y) n true w true rest :=
    refine_path ePath allColliders
  exact condition ⟨n, w, rest, widened, nExcluded, wRoot, witnessPath, widenedValid,
    .inr rfl, fun v member => .inl (allSelected v member)⟩

theorem boundary_le_candidate {g : Diagram V} {A Z : V → Prop} {y : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ A y)
    (targetRoot : roots g A y y) (validZ : valid g A y Z) (condition : passes g A y) :
    let h := properBackdoor g A y
    let O := runge g A y
    Subset (boundary h (closure h A y (enlarged h A O Z)) (roots g A y)) O := by
  dsimp only
  have oValid := runge_valid irrefl different targetRoot validZ
  have plusValid := valid_enlarged targetRoot oValid.1 validZ
  have covered := all_boundary_colliders_in_candidate irrefl different targetRoot validZ condition
  intro v boundary
  apply (runge_iff_parent_or_collider irrefl different targetRoot validZ).mpr
  rcases (boundary_iff_parent_or_collider irrefl different targetRoot plusValid).mp boundary with
      parent | collider | ⟨c, collider, arrow⟩
  · exact .inl parent
  · exact .inr (.inl (covered collider))
  · exact .inr (.inr ⟨c, covered collider, arrow⟩)

def passesII (g : Diagram V) (A : V → Prop) (y : V) : Prop :=
  apart g A (Difference (runge g A y) (ssr g A y)) (ssr g A y)

/-- Conditions I and II give actual full-graph separations for the three
comparison steps, and certify the validity of both intermediate sets. -/
theorem joint_graphical_sufficiency {g : Diagram V} {A Z : V → Prop} {y : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ A y)
    (targetRoot : roots g A y y) (validZ : valid g A y Z)
    (conditionI : passes g A y) (conditionII : passesII g A y) :
    let h := properBackdoor g A y
    let O := runge g A y
    let B := shared h A O Z
    apart g A (added h A O Z) Z ∧
      valid g A y (enlarged h A O Z) ∧ valid g A y B ∧
      (∀ q, removed O Z q → MSeparated g (Union A B) y q) ∧
      apart g A (Difference O B) B := by
  let h := properBackdoor g A y
  let O := runge g A y
  let S := ssr g A y
  let B := shared h A O Z
  have oValid := runge_valid irrefl different targetRoot validZ
  have sValid := ssr_valid irrefl different targetRoot validZ
  have retainedAllowed : ∀ b, B b → allowed g A y b := fun _ hb => oValid.1 hb.1
  have secondH : apart h A (Difference O S) S := by
    intro v member
    exact (JointBackdoorAdapter.treatment_separated_iff (oValid.1 member.1)
      (fun _ s => sValid.1 s)).mp (conditionII v member)
  obtain ⟨first, validPlus, validB, middle, last⟩ := comparisons_from_boundary
    irrefl different targetRoot oValid.1 (ssr_subset_runge g A y) validZ
    secondH (boundary_le_candidate irrefl different targetRoot validZ conditionI)
  refine ⟨?_, validPlus, validB, ?_, ?_⟩
  · intro d member
    exact (JointBackdoorAdapter.treatment_separated_iff (oValid.1 member.1)
      (fun _ hz => validZ.1 hz)).mpr (first d member)
  · intro q member
    exact (JointBackdoorAdapter.outcome_separated_iff different
      (JointBackdoorAdapter.allowed_not_treatment (validZ.1 member.1))
      (fun _ ha => .inl ha)).mpr (middle q member)
  · intro d member
    exact (JointBackdoorAdapter.treatment_separated_iff (oValid.1 member.1)
      retainedAllowed).mpr (last d member)

end NPAdjustment.JointConditionI

#print axioms NPAdjustment.JointConditionI.all_boundary_colliders_in_candidate
#print axioms NPAdjustment.JointConditionI.joint_graphical_sufficiency
