import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MaximalAridClosureProjection

/-! Compute the graph-theoretic reachable closures, using fixability in
the current random vertex set. The result is the least reachable
superset of the seed. -/

namespace CtfLean.ReachableAridClosures

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkSchedule MAGMarkExtension FiniteProjectionCover
open AridInducingPaths MaximalAridClosureProjection

variable {V : Type} {g h : Diagram V}

abbrev WithinDirected (g : Diagram V) (remaining : V → Prop) : Rel V :=
  fun x y => remaining x ∧ remaining y ∧ g.directed x y

def Fixable (g : Diagram V) (remaining : V → Prop) (v : V) : Prop :=
  ∀ x, v ≠ x →
    ¬ (Ancestor (WithinDirected g remaining) v x ∧ Ancestor (WithinSpouse g remaining) v x)

def Without (remaining : V → Prop) (v : V) : V → Prop :=
  fun x => remaining x ∧ x ≠ v

/-- Fixing a vertex changes no mark between two remaining random
vertices, so eligibility can be evaluated on their induced graph. -/
inductive ReachableFrom (g : Diagram V) : (V → Prop) → (V → Prop) → Prop
  | here (current : V → Prop) : ReachableFrom g current current
  | fix : current v → Fixable g current v → ReachableFrom g (Without current v) last →
      ReachableFrom g current last

private theorem fixable_restricts {large small : V → Prop} (contained : ∀ x, small x → large x)
    {v : V} (fixable : Fixable g large v) : Fixable g small v := by
  intro x proper pair
  apply fixable x proper
  constructor
  · apply ancestor_mono (r := WithinDirected g small) _ pair.1
    exact fun {a b} edge => ⟨contained a edge.1, contained b edge.2.1, edge.2.2⟩
  · apply ancestor_mono (r := WithinSpouse g small) _ pair.2
    exact fun {a b} edge => ⟨contained a edge.1, contained b edge.2.1, edge.2.2⟩

theorem ReachableFrom.subset {current last : V → Prop} (route : ReachableFrom g current last) :
    ∀ x, last x → current x := by
  induction route with
  | here => exact fun _ h => h
  | fix _ _ _ ih => exact fun x h => (ih x h).1

structure Terminal (g : Diagram V) (seed remaining : V → Prop) : Prop where
  includes : ∀ x, seed x → remaining x
  onlySeedsFixable : ∀ x, remaining x → Fixable g remaining x → seed x

private noncomputable def countRemaining (current : V → Prop) (vertices : List V) : Nat := by
  classical exact vertices.countP (fun x => decide (current x))

private theorem removal_decreases {current : V → Prop} {vertices : List V} {x : V}
    (member : x ∈ vertices) (existsX : current x) :
    countRemaining (Without current x) vertices < countRemaining current vertices := by
  classical
  obtain ⟨before, after, form⟩ := List.append_of_mem member
  rw [form]
  have restrict (xs : List V) : countRemaining (Without current x) xs ≤ countRemaining current xs := by
    apply List.countP_mono_left
    intro key _ checked
    exact decide_eq_true (of_decide_eq_true (p := Without current x key) checked).1
  have front := restrict before
  have tail := restrict after
  have accepted : decide (current x) = true := decide_eq_true existsX
  have removed : decide (Without current x x) = false := decide_eq_false (fun left => left.2 rfl)
  simp only [countRemaining, List.countP_append, List.countP_cons,
    accepted, removed, Bool.false_eq_true, ite_true, ite_false] at front tail ⊢
  omega

theorem terminal_reachable_superset_exists (finite : Enumerated V) (seed : V → Prop) :
    ∃ remaining, ReachableFrom g (fun _ => True) remaining ∧ Terminal g seed remaining := by
  classical
  obtain ⟨vertices, all⟩ := finite
  have find (n : Nat) : ∀ current : V → Prop, countRemaining current vertices = n →
      (∀ x, seed x → current x) → ∃ last, ReachableFrom g current last ∧ Terminal g seed last := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current count includes
      by_cases available : ∃ v, current v ∧ ¬ seed v ∧ Fixable g current v
      · obtain ⟨v, present, notSeed, canFix⟩ := available
        have lower := count ▸ removal_decreases (all v) present
        have keeps (x : V) (inSeed : seed x) : Without current v x :=
          ⟨includes x inSeed, fun eq => notSeed (eq ▸ inSeed)⟩
        obtain ⟨final, run, terminal⟩ := ih _ lower (Without current v) rfl keeps
        exact ⟨final, .fix present canFix run, terminal⟩
      · exact ⟨current, .here current, includes, fun x has can =>
          Classical.byContradiction (fun outside => available ⟨x, has, outside, can⟩)⟩
  exact find _ (fun _ => True) rfl (fun _ _ => trivial)

/-- Any reachable superset of the seed retains every element of the
terminal closure. Removed vertices remain fixable under induced
restriction, which proves leastness without choosing a fix order. -/
theorem terminal_subset_of_reachable_superset {seed closure last : V → Prop}
    (terminal : Terminal g seed closure) (route : ReachableFrom g (fun _ => True) last)
    (containsSeed : ∀ x, seed x → last x) : ∀ x, closure x → last x := by
  have aux {current final : V → Prop} (run : ReachableFrom g current final)
      (containsClosure : ∀ v, closure v → current v)
      (retainsSeed : ∀ v, seed v → final v) :
      ∀ v, closure v → final v := by
    induction run with
    | here => exact containsClosure
    | @fix current v final stillPresent canFix suffix ih =>
      have noFinal : ¬ final v := fun present => (suffix.subset v present).2 rfl
      have absent : ¬ closure v := by
        intro inClosure
        exact noFinal (retainsSeed v (terminal.onlySeedsFixable v inClosure (fixable_restricts containsClosure canFix)))
      apply ih _ retainsSeed
      intro x inClosure
      exact ⟨containsClosure x inClosure, fun eq => absent (eq ▸ inClosure)⟩
  exact aux route (fun _ _ => trivial) containsSeed

theorem terminal_reachable_superset_unique {seed first second : V → Prop}
    (firstReachable : ReachableFrom g (fun _ => True) first)
    (secondReachable : ReachableFrom g (fun _ => True) second)
    (firstTerminal : Terminal g seed first) (secondTerminal : Terminal g seed second) :
    first = second := by
  funext x
  apply propext
  exact ⟨terminal_subset_of_reachable_superset firstTerminal secondReachable secondTerminal.includes x,
    terminal_subset_of_reachable_superset secondTerminal firstReachable firstTerminal.includes x⟩

private theorem terminal_has_nonfixable_witness {seed closure : V → Prop} (term : Terminal g seed closure) :
    ClosedUnderUnfixedDistrict g seed closure := by
  refine ⟨term.includes, ?_⟩
  intro x inside outside
  have notFixable : ¬ Fixable g closure x := fun can => outside (term.onlySeedsFixable x inside can)
  have witness : ∃ y, x ≠ y ∧ Ancestor (WithinDirected g closure) x y ∧ Ancestor (WithinSpouse g closure) x y := by
    apply Classical.byContradiction
    intro absent
    exact notFixable (fun y off both => absent ⟨y,off,both⟩)
  obtain ⟨y, off, path, district⟩ := witness
  have yInside : closure y := by
    cases path with
    | refl => exact inside
    | tail _ edge => exact edge.2.1
  exact ⟨y, yInside, off, ancestor_mono (fun {_ _} edge => edge.2.2) path, district⟩

noncomputable def reachableClosure (g : Diagram V) (finite : Enumerated V) : ClosureFamily V :=
  fun seed => Classical.choose (terminal_reachable_superset_exists (g := g) finite seed)

theorem reachable_closure_spec (g : Diagram V) (finite : Enumerated V) (seed : V → Prop) :
    ReachableFrom g (fun _ => True) (reachableClosure g finite seed) ∧ Terminal g seed (reachableClosure g finite seed) :=
  Classical.choose_spec (terminal_reachable_superset_exists (g := g) finite seed)

noncomputable def maximalArid (g : Diagram V) (finite : Enumerated V) : Diagram V :=
  aridProjection g (reachableClosure g finite)

theorem maximal_arid_projection_matches_contained_MAG
    (finite : Enumerated V) (acyclic : Acyclic g) (loopless : ∀ x, ¬ Spouses g x x)
    (mag : BaseMAG h) (projects : ProjectsTo g h) (contains : Includes h g) :
    SameMarkedEdges (maximalArid g finite) h :=
  defined_arid_projection_matches_contained_MAG finite acyclic loopless mag projects contains
    (reachableClosure g finite) (fun seed => terminal_has_nonfixable_witness (reachable_closure_spec g finite seed).2)

#print axioms terminal_reachable_superset_exists
#print axioms terminal_reachable_superset_unique
#print axioms maximal_arid_projection_matches_contained_MAG

end CtfLean.ReachableAridClosures
