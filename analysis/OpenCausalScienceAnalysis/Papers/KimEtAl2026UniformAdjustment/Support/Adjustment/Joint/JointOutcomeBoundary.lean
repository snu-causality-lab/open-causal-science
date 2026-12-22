import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointCanonicalAdjustment
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.OutcomeBoundary
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.GraphicalSeparationRules

namespace NPAdjustment.JointOutcomeBoundary

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open CtfLean.MActiveWalks NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts
open NPAdjustment.SetEndpointAugmentation
open NPAdjustment.DagAdjustmentCompletion (dagView)

variable {V : Type}

abbrev properBackdoor (g : Diagram V) (sources : V → Prop) (target : V) : Diagram V :=
  JointCanonicalAdjustment.properBackdoor g sources target

def roots (g : Diagram V) (sources : V → Prop) (target : V) : V → Prop :=
  JointGraph.CausalNode g.directed sources target

def allowed (g : Diagram V) (sources : V → Prop) (target : V) (v : V) : Prop :=
  ¬ JointGraph.Forbidden g.directed sources target v

def valid (g : Diagram V) (sources : V → Prop) (target : V) (selected : V → Prop) : Prop :=
  JointCanonicalAdjustment.validFor (properBackdoor g sources target) sources target
    (allowed g sources target) selected

def boundary (g : Diagram V) (within causal : V → Prop) (v : V) : Prop :=
  ¬ causal v ∧ ∃ w, causal w ∧ augment g within w v

def ancestralAllowed (g : Diagram V) (sources : V → Prop) (target : V) : V → Prop :=
  JointCanonicalAdjustment.completion (properBackdoor g sources target) sources target
    (allowed g sources target) (fun _ => False)

def colliderUniverse (g : Diagram V) (sources : V → Prop) (target : V) (v : V) : Prop :=
  allowed g sources target v ∧
    (ancestralAllowed g sources target v ∨
      separated (properBackdoor g sources target) sources v (ancestralAllowed g sources target))

def runge (g : Diagram V) (sources : V → Prop) (target : V) : V → Prop :=
  let h := properBackdoor g sources target
  boundary h (closure h sources target (colliderUniverse g sources target)) (roots g sources target)

def ssr (g : Diagram V) (sources : V → Prop) (target : V) : V → Prop :=
  let h := properBackdoor g sources target
  boundary h (closure h sources target (fun _ => False)) (roots g sources target)

theorem root_outside_sources {g : Diagram V} {sources : V → Prop} {target w : V}
    (root : roots g sources target w) : ¬ sources w := root.1

theorem root_outside_allowed {g : Diagram V} {sources : V → Prop} {target w : V}
    (root : roots g sources target w) : ¬ allowed g sources target w :=
  fun ok => ok (.inr ⟨w, root, .refl _⟩)

theorem source_outside_allowed {g : Diagram V} {sources : V → Prop} {target a : V}
    (ha : sources a) : ¬ allowed g sources target a := fun ok => ok (.inl ha)

theorem root_reaches_target {g : Diagram V} {sources : V → Prop} {target w : V}
    (root : roots g sources target w) : Ancestor (properBackdoor g sources target).directed w target := by
  rcases root with ⟨_, _, _, _, _, _, _, route⟩
  exact JointCanonicalAdjustment.untreated_path_retained route

private theorem directed_mark_lifts {g : Diagram V} {x y : V} {i o : Bool}
    (mark : markedEdge (dagView g.directed) x i y o) : markedEdge g x i y o := by
  rcases mark with forward | backwards | ⟨_, _, impossible⟩
  · exact .inl forward
  · exact .inr (.inl backwards)
  · exact (impossible.elim id id).elim

private theorem directed_walk_lifts {g : Diagram V} {selected : V → Prop}
    {x y : V} {i o : Bool} {inside : List V}
    (walk : MixedWalk (dagView g.directed) (ActiveAt (dagView g.directed) selected) x i y o inside) :
    MixedWalk g (ActiveAt g selected) x i y o inside := by
  induction walk with
  | edge mark => exact .edge (directed_mark_lifts mark)
  | prepend mark turn _ ih => exact .prepend (directed_mark_lifts mark) turn ih

theorem no_treated_descendant_of_root {g : Diagram V} {sources selected : V → Prop}
    {target w a : V} (irrefl : ∀ v, ¬ g.directed v v)
    (different : ¬ sources target) (adjusts : valid g sources target selected)
    (root : roots g sources target w) (ha : sources a) : ¬ Ancestor g.directed w a := by
  have dagValid : JointGraph.Valid g.directed sources target selected := by
    refine ⟨fun v hz => adjusts.1 hz, ?_⟩
    intro t ht connected
    obtain ⟨i, o, inside, walk, simple⟩ := connected
    exact adjusts.2 t ht ⟨i, o, inside, directed_walk_lifts walk, simple⟩
  exact JointGraph.no_forbidden_ancestor_of_treatment irrefl different dagValid root ha

private theorem untreated_of_no_treated_descendant {g : Diagram V} {sources : V → Prop}
    {w v : V} (outside : ∀ x, Ancestor g.directed w x → ¬ sources x)
    (path : Ancestor g.directed w v) : JointGraph.UntreatedPath g.directed sources w v := by
  induction path with
  | refl => exact .refl _
  | tail before edge ih => exact .tail ih ⟨edge, outside _ before, outside _ (.tail before edge)⟩

private theorem descendant_ancestor_of_target_is_root {g : Diagram V} {sources selected : V → Prop}
    {target w v : V} (irrefl : ∀ x, ¬ g.directed x x)
    (different : ¬ sources target) (adjusts : valid g sources target selected)
    (root : roots g sources target w) (fromRoot : Ancestor g.directed w v)
    (toTarget : Ancestor g.directed v target) : roots g sources target v := by
  have noTreatment (x : V) (reaches : Ancestor g.directed w x) : ¬ sources x :=
    fun hx => no_treated_descendant_of_root irrefl different adjusts root hx reaches
  have stem := untreated_of_no_treated_descendant noTreatment fromRoot
  have tail := untreated_of_no_treated_descendant (sources := sources)
    (fun x reaches => noTreatment x (ancestor_trans fromRoot reaches)) toTarget
  rcases root with ⟨_, a, h, ha, head, hn, path, _⟩
  exact ⟨noTreatment v fromRoot, a, h, ha, head, hn, ancestor_trans path stem, tail⟩

/-- Within the relevant ancestor set, every forbidden vertex other than a
source belongs to a proper causal path. -/
theorem closure_outside_roots_allowed {g : Diagram V} {sources selected : V → Prop}
    {target v : V} (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (adjusts : valid g sources target selected)
    (within : closure (properBackdoor g sources target) sources target selected v)
    (nonSource : ¬ sources v) (nonRoot : ¬ roots g sources target v) : allowed g sources target v := by
  rintro (source | ⟨w, root, fromRoot⟩)
  · exact nonSource source
  · obtain ⟨u, seed | seed | seed, towards⟩ := within
    · exact no_treated_descendant_of_root irrefl different adjusts root seed
        (ancestor_trans fromRoot (JointCanonicalAdjustment.ancestor_to_original towards))
    · subst u
      exact nonRoot (descendant_ancestor_of_target_is_root irrefl different adjusts root fromRoot
        (JointCanonicalAdjustment.ancestor_to_original towards))
    · exact adjusts.1 seed (.inr ⟨w, root,
        ancestor_trans fromRoot (JointCanonicalAdjustment.ancestor_to_original towards)⟩)

theorem closure_ancestor_closed {g : Diagram V} {sources selected : V → Prop} {target x y : V}
    (route : Ancestor g.directed x y) (within : closure g sources target selected y) :
    closure g sources target selected x := by
  obtain ⟨u, seed, onward⟩ := within
  exact ⟨u, seed, ancestor_trans route onward⟩

theorem closure_contains_roots {g : Diagram V} {sources selected : V → Prop} {target w : V}
    (root : roots g sources target w) :
    closure (properBackdoor g sources target) sources target selected w :=
  ⟨target, .inr (.inl rfl), root_reaches_target root⟩

private theorem augmented_of_arrow {g : Diagram V} {within : V → Prop} {x y : V}
    (irrefl : ∀ v, ¬ g.directed v v) (arrow : g.directed x y) (hx : within x) (hy : within y) :
    augment g within x y := by
  have distinct : x ≠ y := by
    intro equal
    subst y
    exact irrefl x arrow
  exact ⟨hx, hy, false, true, [], .single distinct (.inl ⟨rfl, rfl, arrow⟩)⟩

private theorem reach_of_directed_arm {g : Diagram V} {sources selected : V → Prop}
    {target w x : V} (irrefl : ∀ v, ¬ g.directed v v)
    (outside : ∀ v, Ancestor g.directed w v → ¬ selected v) (arm : Ancestor g.directed w x)
    (within : closure g sources target selected x) :
    Reach (avoiding (augment g (closure g sources target selected)) selected) w x := by
  induction arm with
  | refl => exact .refl
  | @tail u v before arrow ih =>
    have uWithin := closure_ancestor_closed (.tail (.refl u) arrow) within
    exact .step (ih uWithin) (.inl ⟨outside u before, outside v (.tail before arrow),
      augmented_of_arrow irrefl arrow uWithin within⟩)

theorem root_reaches_outcome {g : Diagram V} {sources selected : V → Prop} {target w : V}
    (irrefl : ∀ x, ¬ g.directed x x) (adjusts : valid g sources target selected)
    (root : roots g sources target w) :
    let h := properBackdoor g sources target
    Reach (avoiding (augment h (closure h sources target selected)) selected) w target := by
  apply reach_of_directed_arm (g := properBackdoor g sources target)
    (fun v edge => irrefl v edge.1) _ (root_reaches_target root)
    ⟨target, .inr (.inl rfl), .refl _⟩
  intro v reaches inSelected
  exact adjusts.1 inSelected (.inr ⟨w, root, JointCanonicalAdjustment.ancestor_to_original reaches⟩)

theorem no_augmented_reach_to_root {g : Diagram V} {sources selected : V → Prop} {target a w : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (adjusts : valid g sources target selected) (targetRoot : roots g sources target target)
    (ha : sources a) (root : roots g sources target w) :
    let h := properBackdoor g sources target
    ¬ Reach (avoiding (augment h (closure h sources target selected)) selected) a w := by
  dsimp only
  intro connects
  have hSep := (separated_iff_no_augmented_reach (properBackdoor g sources target) sources selected
    target different (fun ht => root_outside_allowed targetRoot (adjusts.1 ht))
    (fun t ht hz => source_outside_allowed ht (adjusts.1 hz))).mp adjusts.2
  exact hSep a ha (connects.append (root_reaches_outcome irrefl adjusts root))

theorem treated_not_augmented_to_root {g : Diagram V} {sources selected : V → Prop} {target a w : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (adjusts : valid g sources target selected) (targetRoot : roots g sources target target)
    (ha : sources a) (root : roots g sources target w) :
    let h := properBackdoor g sources target
    ¬ augment h (closure h sources target selected) a w := by
  dsimp only
  intro adj
  apply no_augmented_reach_to_root irrefl different adjusts targetRoot ha root
  exact .step .refl (.inl ⟨fun hz => source_outside_allowed ha (adjusts.1 hz),
    fun hz => root_outside_allowed root (adjusts.1 hz), adj⟩)

theorem boundary_within {g : Diagram V} {within causal : V → Prop} {v : V}
    (atBoundary : boundary g within causal v) : within v := by
  obtain ⟨_, _, _, adjacent⟩ := atBoundary
  exact adjacent.2.1

theorem boundary_mono {g : Diagram V} {within larger causal : V → Prop}
    (included : Subset within larger) : Subset (boundary g within causal) (boundary g larger causal) := by
  rintro _ ⟨notRoot, w, root, adj⟩
  exact ⟨notRoot, w, root, augment_mono included adj⟩

theorem boundary_ancestor_subset {g : Diagram V} {sources selected : V → Prop} {target : V}
    {extra : V → Prop} (inside : Subset extra (closure g sources target selected)) :
    Subset (closure g sources target extra) (closure g sources target selected) := by
  rintro _ ⟨u, fromSource | fromTarget | fromExtra, route⟩
  · exact ⟨u, .inl fromSource, route⟩
  · exact ⟨u, .inr (.inl fromTarget), route⟩
  · exact closure_ancestor_closed route (inside fromExtra)

/-- Any route avoiding a separator that contains the full boundary stays
outside the root set if it starts outside. -/
theorem reach_stays_outside_boundary {g : Diagram V} {within causal selected : V → Prop} {x y : V}
    (included : Subset (boundary g within causal) selected) (start : ¬ causal x)
    (route : Reach (avoiding (augment g within) selected) x y) : ¬ causal y := by
  induction route with
  | refl => exact start
  | @step u v _ edge ih =>
    intro root
    have routeBack : avoiding (augment g within) selected v u := by
      rcases edge with ⟨hu, hv, towards⟩ | backwards
      · exact ⟨hv, hu, augment_symm towards⟩
      · exact backwards
    exact routeBack.2.1 (included ⟨ih, v, root, routeBack.2.2⟩)

/-- The outcome boundary of the joint ancestral augmented graph of a valid
set is itself valid. -/
theorem boundary_of_valid_is_valid {g : Diagram V} {sources selected : V → Prop} {target : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) :
    let h := properBackdoor g sources target
    valid g sources target (boundary h (closure h sources target selected) (roots g sources target)) := by
  let h := properBackdoor g sources target
  let within := closure h sources target selected
  let b := boundary h within (roots g sources target)
  have permitted : Subset b (allowed g sources target) := by
    rintro v ⟨notRoot, w, root, adjacent⟩
    have nonSource : ¬ sources v := fun ha => treated_not_augmented_to_root irrefl different
      adjusts targetRoot ha root (augment_symm adjacent)
    exact closure_outside_roots_allowed irrefl different adjusts adjacent.2.1 nonSource notRoot
  refine ⟨permitted, (separated_iff_no_augmented_reach h sources b target different
    (fun hz => root_outside_allowed targetRoot (permitted hz))
    (fun a ha hz => source_outside_allowed ha (permitted hz))).mpr ?_⟩
  intro a ha reaches
  have larger : Subset (closure h sources target b) within :=
    boundary_ancestor_subset (fun {_} hz => boundary_within hz)
  have inLarger : Reach (avoiding (augment h within) b) a target := by
    apply Reach.inclusion _ reaches
    rintro x y ⟨hx, hy, edge⟩
    exact ⟨hx, hy, augment_mono larger edge⟩
  exact reach_stays_outside_boundary (fun {_} h => h) (fun root => root_outside_sources root ha)
    inLarger targetRoot

end NPAdjustment.JointOutcomeBoundary

#print axioms NPAdjustment.JointOutcomeBoundary.no_treated_descendant_of_root
#print axioms NPAdjustment.JointOutcomeBoundary.boundary_of_valid_is_valid
