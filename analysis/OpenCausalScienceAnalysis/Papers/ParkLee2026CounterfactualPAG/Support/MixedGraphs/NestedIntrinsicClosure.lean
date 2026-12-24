import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ReachableAridClosures

/-! The actual reachability operations on random vertices in the
recursive nested factorization, and singleton recursive heads. -/

namespace CtfLean.NestedIntrinsicClosure

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection AridInducingPaths ReachableAridClosures

variable {V : Type} {g : Diagram V}

def RandomAncestral (g : Diagram V) (current keep : V → Prop) : Prop :=
  (∀ x, keep x → current x) ∧
    ∀ parent child, current parent → keep child → Ancestor (WithinDirected g current) parent child → keep parent

def DistrictOf (g : Diagram V) (current keep : V → Prop) : Prop :=
  ∃ center, current center ∧
    ∀ member, keep member ↔ current member ∧ Ancestor (WithinSpouse g current) center member

inductive RecursiveReachable (g : Diagram V) : (V → Prop) → (V → Prop) → Prop
  | here (current : V → Prop) : RecursiveReachable g current current
  | marginalize : RandomAncestral g current keep → RecursiveReachable g keep last →
      RecursiveReachable g current last
  | district : DistrictOf g current keep → RecursiveReachable g keep last →
      RecursiveReachable g current last

def Intrinsic (g : Diagram V) (set : V → Prop) : Prop :=
  (∃ x, set x) ∧ RecursiveReachable g (fun _ => True) set ∧
    ∀ x y, set x → set y → Ancestor (WithinSpouse g set) x y

def RecursiveHead (g : Diagram V) (set : V → Prop) (x : V) : Prop :=
  set x ∧ ∀ y, set y → ¬ g.directed x y

def AncestorsOfSeed (g : Diagram V) (current : V → Prop) (seed : V) : V → Prop :=
  fun x => current x ∧ Ancestor (WithinDirected g current) x seed

def DistrictOfSeed (g : Diagram V) (current : V → Prop) (seed : V) : V → Prop :=
  fun x => current x ∧ Ancestor (WithinSpouse g current) seed x

theorem ancestor_seed_restriction (current : V → Prop) (seed : V) :
    RandomAncestral g current (AncestorsOfSeed g current seed) :=
  ⟨fun _ x => x.1, fun _ _ parent child path => ⟨parent, ancestor_trans path child.2⟩⟩

theorem district_seed_restriction (current : V → Prop) {seed : V} (present : current seed) :
    DistrictOf g current (DistrictOfSeed g current seed) :=
  ⟨seed, present, fun _ => Iff.rfl⟩

private noncomputable def count (current : V → Prop) (vertices : List V) : Nat := by
  classical exact vertices.countP (fun x => decide (current x))

private theorem proper_subset_loses_count {current keep : V → Prop} (sub : ∀ x, keep x → current x)
    (vertices : List V) {lost : V} (listed : lost ∈ vertices) (inCurrent : current lost) (excluded : ¬ keep lost) :
    count keep vertices < count current vertices := by
  classical
  obtain ⟨before, after, split⟩ := List.append_of_mem listed
  have bounded (pieces : List V) : count keep pieces ≤ count current pieces :=
    List.countP_mono_left (fun v _ found => decide_eq_true (sub v (of_decide_eq_true found)))
  have beforeBound := bounded before
  have afterBound := bounded after
  have old : decide (current lost) = true := decide_eq_true inCurrent
  have new : decide (keep lost) = false := decide_eq_false excluded
  rw [split]
  simp only [count, List.countP_append, List.countP_cons, old, new, Bool.false_eq_true,
    ite_true, ite_false] at beforeBound afterBound ⊢
  omega

structure ClosedAroundSeed (g : Diagram V) (seed : V) (set : V → Prop) : Prop where
  contains : set seed
  ancestors : ∀ x, set x → Ancestor (WithinDirected g set) x seed
  spouses : ∀ x, set x → Ancestor (WithinSpouse g set) seed x

/-- Alternating the actual ancestral marginal and district restrictions
terminates on a finite graph and yields the closed intrinsic set around
one vertex. -/
theorem recursive_singleton_closure_exists (finite : Enumerated V) (seed : V) :
    ∃ set, RecursiveReachable g (fun _ => True) set ∧ ClosedAroundSeed g seed set := by
  classical
  obtain ⟨vertices, every⟩ := finite
  have finish (n : Nat) : ∀ current : V → Prop, count current vertices = n → current seed →
      ∃ set, RecursiveReachable g current set ∧ ClosedAroundSeed g seed set := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current size seedPresent
      by_cases ancestorShrink : ∃ x, current x ∧ ¬ Ancestor (WithinDirected g current) x seed
      · obtain ⟨lost, present, noPath⟩ := ancestorShrink
        have narrower : count (AncestorsOfSeed g current seed) vertices < n :=
          size ▸ proper_subset_loses_count (fun _ x => x.1) vertices (every lost) present (fun x => noPath x.2)
        obtain ⟨set, further, endClosed⟩ := ih _ narrower _ rfl ⟨seedPresent, .refl seed⟩
        exact ⟨set, .marginalize (ancestor_seed_restriction current seed) further, endClosed⟩
      by_cases districtShrink : ∃ x, current x ∧ ¬ Ancestor (WithinSpouse g current) seed x
      · obtain ⟨lost, present, noPath⟩ := districtShrink
        have narrower : count (DistrictOfSeed g current seed) vertices < n :=
          size ▸ proper_subset_loses_count (fun _ x => x.1) vertices (every lost) present (fun x => noPath x.2)
        obtain ⟨set, further, endClosed⟩ := ih _ narrower _ rfl ⟨seedPresent, .refl seed⟩
        exact ⟨set, .district (district_seed_restriction current seedPresent) further, endClosed⟩
      exact ⟨current, .here current, seedPresent,
        fun x inside => Classical.byContradiction (fun blocked => ancestorShrink ⟨x, inside, blocked⟩),
        fun x inside => Classical.byContradiction (fun blocked => districtShrink ⟨x, inside, blocked⟩)⟩
  exact finish _ (fun _ => True) rfl trivial

private theorem spouse_path_reversed {set : V → Prop} {x y : V}
    (path : Ancestor (WithinSpouse g set) x y) : Ancestor (WithinSpouse g set) y x := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih =>
    exact ancestor_trans (.tail (.refl _) ⟨edge.2.1, edge.1, edge.2.2.elim Or.inr Or.inl⟩) ih

private theorem nontrivial_route_has_first_arrow {r : Rel V} {a b : V}
    (path : Ancestor r a b) (different : a ≠ b) : ∃ later, r a later := by
  classical
  induction path with
  | refl => exact (different rfl).elim
  | @tail mid finish route edge ih =>
    by_cases same : a = mid
    · exact ⟨finish, same.symm ▸ edge⟩
    · exact ih same

/-- Evans–Richardson Lemma 4.8 in the finite no-selection graph:
each singleton is exactly the sterile head of an intrinsic set reached
by the two recursive factorization operations. -/
theorem singleton_is_recursive_head (finite : Enumerated V) (acyclic : Acyclic g) (seed : V) :
    ∃ set, Intrinsic g set ∧ ∀ x, RecursiveHead g set x ↔ x = seed := by
  obtain ⟨set, reachable, closure⟩ := recursive_singleton_closure_exists (g := g) finite seed
  refine ⟨set, ⟨⟨seed, closure.contains⟩, reachable, ?_⟩, ?_⟩
  · intro x y first last
    exact ancestor_trans (spouse_path_reversed (closure.spouses x first)) (closure.spouses y last)
  · intro x
    constructor
    · intro head
      apply Classical.byContradiction
      intro off
      obtain ⟨child, retained⟩ := nontrivial_route_has_first_arrow (closure.ancestors x head.1) off
      exact head.2 child retained.2.1 retained.2.2
    · intro eq
      subst x
      refine ⟨closure.contains, ?_⟩
      intro child inside arrow
      have returns := ancestor_mono (r := WithinDirected g set) (fun {_ _} e => e.2.2)
        (closure.ancestors child inside)
      exact acyclic arrow returns

#print axioms recursive_singleton_closure_exists
#print axioms singleton_is_recursive_head

end CtfLean.NestedIntrinsicClosure
