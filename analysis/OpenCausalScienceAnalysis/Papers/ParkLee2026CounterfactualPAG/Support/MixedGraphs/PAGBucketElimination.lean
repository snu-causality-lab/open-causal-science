import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGRootedBucketOrientation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! Construct rooted perfect-elimination orders using the simplicial
vertices of induced subgraphs of each original circle bucket. -/

namespace CtfLean.PAGBucketElimination

open PAGBucketReachability PAGRootedBucketOrientation

variable {V Bucket : Type} [DecidableEq V]
variable {bucket : V → Bucket} {possible : V → V → Prop} {selected : V → Prop}

def SimplicialIn (bucket : V → Bucket) (possible : V → V → Prop) (remaining : Finset V)
    (x : V) : Prop :=
  ∀ p ∈ remaining, ∀ q ∈ remaining, bucket p = bucket x → bucket q = bucket x →
    possible p x → possible q x → p ≠ q → possible p q

/-- Only the two-simplicial-vertices property of induced chordal bucket
graphs is needed for construction with prescribed last vertices. -/
def TwoSimplicialVertices (bucket : V → Bucket) (possible : V → V → Prop) : Prop :=
  ∀ remaining : Finset V, (∀ p ∈ remaining, ∀ q ∈ remaining, bucket p = bucket q) →
    1 < remaining.card →
    ∃ p ∈ remaining, ∃ q ∈ remaining, p ≠ q ∧
      SimplicialIn bucket possible remaining p ∧ SimplicialIn bucket possible remaining q

private theorem remove_simplicial (existsTwo : TwoSimplicialVertices bucket possible)
    (one : OneSourcePerBucket bucket selected) (remaining : Finset V) (nonempty : remaining.Nonempty) :
    ∃ x ∈ remaining, SimplicialIn bucket possible remaining x ∧
      (selected x → ∀ y ∈ remaining, bucket y = bucket x → y = x) := by
  classical
  obtain ⟨start, inStart⟩ := nonempty
  by_cases another : ∃ y ∈ remaining, bucket y = bucket start ∧ y ≠ start
  · obtain ⟨y, inY, yBucket, different⟩ := another
    let cluster := remaining.filter (fun x => bucket x = bucket start)
    have inCluster (x : V) : x ∈ cluster ↔ x ∈ remaining ∧ bucket x = bucket start := Finset.mem_filter
    have sameBucket (p : V) (inP : p ∈ cluster) (q : V) (inQ : q ∈ cluster) : bucket p = bucket q :=
      ((inCluster p).mp inP).2.trans (((inCluster q).mp inQ).2.symm)
    have more : 1 < cluster.card := Finset.one_lt_card.mpr
      ⟨y, (inCluster y).mpr ⟨inY, yBucket⟩, start, (inCluster start).mpr ⟨inStart, rfl⟩, different⟩
    obtain ⟨p, inP, q, inQ, distinct, simpleP, simpleQ⟩ := existsTwo cluster sameBucket more
    have canUse (x : V) (contained : x ∈ cluster) (unselected : ¬ selected x)
        (simplicial : SimplicialIn bucket possible cluster x) :
        ∃ x ∈ remaining, SimplicialIn bucket possible remaining x ∧
          (selected x → ∀ y ∈ remaining, bucket y = bucket x → y = x) := by
      refine ⟨x, ((inCluster x).mp contained).1, ?_, fun chosen => (unselected chosen).elim⟩
      intro a aMem b bMem aSame bSame first last unequal
      have xBucket := ((inCluster x).mp contained).2
      exact simplicial a ((inCluster a).mpr ⟨aMem, aSame.trans xBucket⟩)
        b ((inCluster b).mpr ⟨bMem, bSame.trans xBucket⟩) aSame bSame first last unequal
    by_cases pSelected : selected p
    · exact canUse q inQ (fun qSelected => distinct (one p q pSelected qSelected (sameBucket p inP q inQ))) simpleQ
    · exact canUse p inP pSelected simpleP
  · have sole (y : V) (inY : y ∈ remaining) (same : bucket y = bucket start) : y = start :=
      Classical.byContradiction fun distinct => another ⟨y, inY, same, distinct⟩
    refine ⟨start, inStart, ?_, fun _ => sole⟩
    intro p inP q inQ pSame qSame _ _ different
    exact (different ((sole p inP pSame).trans (sole q inQ qSame).symm)).elim

private structure RankedElimination (remaining : Finset V) (bucket : V → Bucket)
    (possible : V → V → Prop) (selected : V → Prop) where
  position : V → Nat
  bounded : ∀ x ∈ remaining, position x < remaining.card
  strictWithin : ∀ x ∈ remaining, ∀ y ∈ remaining,
    bucket x = bucket y → position x = position y → x = y
  rootLast : ∀ x ∈ remaining, ∀ y ∈ remaining,
    selected y → bucket x = bucket y → x ≠ y → position x < position y
  laterNeighbors : ∀ x ∈ remaining, ∀ y ∈ remaining, ∀ z ∈ remaining,
    bucket x = bucket z → bucket y = bucket z → possible x z → possible y z →
    position z < position x → position z < position y → x ≠ y → possible x y

private theorem ranked_elimination (existsTwo : TwoSimplicialVertices bucket possible)
    (one : OneSourcePerBucket bucket selected) (remaining : Finset V) :
    Nonempty (RankedElimination remaining bucket possible selected) := by
  classical
  refine Finset.strongInductionOn remaining ?_
  intro remaining earlier
  by_cases nonempty : remaining.Nonempty
  · obtain ⟨removed, present, simplicial, rootAlone⟩ := remove_simplicial existsTwo one remaining nonempty
    obtain ⟨rest⟩ := earlier (remaining.erase removed) (Finset.erase_ssubset present)
    let position (x : V) := if x = removed then 0 else rest.position x + 1
    have atRemoved : position removed = 0 := ite_eq_left rfl
    have atRest (x : V) (different : x ≠ removed) : position x = rest.position x + 1 := ite_eq_right different
    have inRest (x : V) (different : x ≠ removed) (isPresent : x ∈ remaining) :
        x ∈ remaining.erase removed := Finset.mem_erase.mpr ⟨different, isPresent⟩
    refine ⟨⟨position, ?_, ?_, ?_, ?_⟩⟩
    · intro x isPresent
      by_cases equal : x = removed
      · subst x
        rw [atRemoved]
        exact Finset.card_pos.mpr nonempty
      · rw [atRest x equal]
        have upper := rest.bounded x (inRest x equal isPresent)
        have drops := Finset.card_lt_card (Finset.erase_ssubset present)
        omega
    · intro x inX y inY same equal
      by_cases first : x = removed
      · subst x
        by_cases second : y = removed
        · exact second.symm
        · rw [atRemoved, atRest y second] at equal
          omega
      · by_cases second : y = removed
        · subst y
          rw [atRest x first, atRemoved] at equal
          omega
        · rw [atRest x first, atRest y second] at equal
          exact rest.strictWithin x (inRest x first inX) y (inRest y second inY) same
            (Nat.succ.inj equal)
    · intro x inX y inY chosen same different
      have staysY : y ≠ removed := by
        intro sameY
        subst y
        exact different (rootAlone chosen x inX same)
      rw [atRest y staysY]
      by_cases startsX : x = removed
      · subst x
        rw [atRemoved]
        omega
      · rw [atRest x startsX]
        exact Nat.succ_lt_succ (rest.rootLast x (inRest x startsX inX) y (inRest y staysY inY)
          chosen same different)
    · intro x inX y inY z inZ xBucket yBucket first second beforeX beforeY different
      have staysX : x ≠ removed := by intro same; subst x; rw [atRemoved] at beforeX; omega
      have staysY : y ≠ removed := by intro same; subst y; rw [atRemoved] at beforeY; omega
      by_cases atZ : z = removed
      · subst z
        exact simplicial x inX y inY xBucket yBucket first second different
      · rw [atRest x staysX, atRest z atZ] at beforeX
        rw [atRest y staysY, atRest z atZ] at beforeY
        exact rest.laterNeighbors x (inRest x staysX inX) y (inRest y staysY inY)
          z (inRest z atZ inZ) xBucket yBucket first second (Nat.lt_of_succ_lt_succ beforeX)
          (Nat.lt_of_succ_lt_succ beforeY) different
  · refine ⟨⟨fun _ => 0, ?_, ?_, ?_, ?_⟩⟩
    all_goals
      intro x inX
      exact (nonempty ⟨x, inX⟩).elim

theorem rooted_elimination_exists_from_simplicial_vertices [Fintype V]
    (existsTwo : TwoSimplicialVertices bucket possible) (one : OneSourcePerBucket bucket selected) :
    Nonempty (RootedElimination bucket possible selected) := by
  obtain ⟨order⟩ := ranked_elimination existsTwo one (Finset.univ : Finset V)
  exact ⟨⟨order.position, Fintype.card V, fun x => order.bounded x (Finset.mem_univ x),
    fun x y => order.strictWithin x (Finset.mem_univ x) y (Finset.mem_univ y),
    fun x y => order.rootLast x (Finset.mem_univ x) y (Finset.mem_univ y),
    fun x y z => order.laterNeighbors x (Finset.mem_univ x) y (Finset.mem_univ y) z (Finset.mem_univ z)⟩⟩

#print axioms rooted_elimination_exists_from_simplicial_vertices

end CtfLean.PAGBucketElimination
