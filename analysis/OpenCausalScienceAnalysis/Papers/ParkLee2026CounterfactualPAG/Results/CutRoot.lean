import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGRootedBucketOrientation

/-!
# Changing the source of one circle bucket

Keep the original elimination up to the first removal of p. In its
bucket, eliminate the still present vertices in the fresh order. This
keeps every parent of every earlier vertex and leaves other buckets alone.
-/

namespace CtfLean.CutRoot

open PAGRootedBucketOrientation

variable {V B : Type} {bucket : V → B} {possible : V → V → Prop} {p : V}

/-- The initial segment of the first ordering and the suffix ordered
by the second are separated at the old width. A vertex still in the
suffix can have only suffix vertices as later neighbors. -/
theorem exists_rooted_preserving
    (o : RootedElimination bucket possible (fun _ => False))
    (fresh : RootedElimination bucket possible (· = p)) :
    ∃ order : RootedElimination bucket possible (· = p), ∀ x y,
      (bucket y ≠ bucket p ∨ o.position y < o.position p) →
      parentFromElimination o x y → parentFromElimination order x y := by
  classical
  let moved := fun z => bucket z = bucket p ∧ o.position p ≤ o.position z
  let pos := fun z => if moved z then fresh.position z + o.width else o.position z
  have late (z : V) (hz : moved z) : pos z = fresh.position z + o.width :=
    ite_eq_left hz
  have early (z : V) (hz : ¬ moved z) : pos z = o.position z :=
    ite_eq_right hz
  have separated (x z : V) (hx : ¬ moved x) (hz : moved z) : pos x < pos z := by
    rw [early x hx,late z hz]
    have bound := o.bounded x
    omega
  have oldLater (z x : V) (same : bucket x = bucket z) (hz : ¬ moved z)
      (later : pos z < pos x) : o.position z < o.position x := by
    by_cases hx : moved x
    · have lower : o.position z < o.position p :=
        Nat.lt_of_not_ge (fun le => hz ⟨same.symm.trans hx.1,le⟩)
      exact Nat.lt_of_lt_of_le lower hx.2
    · rwa [early z hz,early x hx] at later
  have newLater (z x : V) (hz : moved z)
      (later : pos z < pos x) : fresh.position z < fresh.position x := by
    have hx : moved x := Classical.byContradiction
      (fun earlyX => Nat.lt_asymm later (separated x z earlyX hz))
    rw [late z hz,late x hx] at later
    omega
  let order : RootedElimination bucket possible (· = p) := {
    position := pos
    width := fresh.width + o.width
    bounded := by
      intro x
      by_cases hx : moved x
      · rw [late x hx]
        have bound := fresh.bounded x
        omega
      · rw [early x hx]
        have bound := o.bounded x
        omega
    strictWithin := by
      intro x y same equal
      by_cases hx : moved x
      · by_cases hy : moved y
        · rw [late x hx,late y hy] at equal
          exact fresh.strictWithin x y same (by omega)
        · exact (Nat.ne_of_lt (separated y x hy hx) equal.symm).elim
      · by_cases hy : moved y
        · exact (Nat.ne_of_lt (separated x y hx hy) equal).elim
        · rw [early x hx,early y hy] at equal
          exact o.strictWithin x y same equal
    rootLast := by
      intro x y chosen same apart
      have hy : moved y := ⟨congrArg bucket chosen,Nat.le_of_eq (congrArg o.position chosen.symm)⟩
      by_cases hx : moved x
      · rw [late x hx,late y hy]
        have later := fresh.rootLast x y chosen same apart
        omega
      · exact separated x y hx hy
    laterNeighborsAdjacent := by
      intro x y z sameX sameY edgeX edgeY laterX laterY apart
      by_cases hz : moved z
      · exact fresh.laterNeighborsAdjacent x y z sameX sameY edgeX edgeY
          (newLater z x hz laterX) (newLater z y hz laterY) apart
      · exact o.laterNeighborsAdjacent x y z sameX sameY edgeX edgeY
          (oldLater z x sameX hz laterX) (oldLater z y sameY hz laterY) apart
  }
  refine ⟨order,?_⟩
  intro x y fixed parent
  refine ⟨parent.1,?_⟩
  rcases parent.2 with across | later
  · exact .inl across
  have hy : ¬ moved y := fun h =>
    fixed.elim (fun outside => outside h.1) (fun lt => Nat.not_le_of_lt lt h.2)
  apply Or.inr
  change pos y < pos x
  by_cases hx : moved x
  · exact separated y x hy hx
  · rwa [early y hy,early x hx]

#print axioms exists_rooted_preserving

end CtfLean.CutRoot
