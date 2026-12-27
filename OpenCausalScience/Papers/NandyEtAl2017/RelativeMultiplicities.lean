module
public import OpenCausalScience.Papers.NandyEtAl2017.JointIDA

/-! # The common factor in joint-IDA multiplicities

Each axis lists distinct edge orientations of one chain component. The
axis predicate requires the specified parent sets for all targets in that
component. For an untouched component the predicate accepts every orientation.
The edge-level assembly bijection in JointIDA connects these choices to DAGs.
https://arxiv.org/pdf/1407.2451#page=18
-/

namespace OpenCausalScience.Papers.NandyEtAl2017.RelativeMultiplicities

@[expose] public section

variable {α : Type}

def matchingAssignments : List (List α × (α → Bool)) → List (List α)
  | [] => [[]]
  | (axis, accepts) :: rest =>
    (axis.filter accepts).flatMap fun choice => (matchingAssignments rest).map (choice :: ·)

def multiplicity (axes : List (List α × (α → Bool))) : Nat :=
  (matchingAssignments axes).length

def unrestrictedAxes (axes : List (List α)) : List (List α × (α → Bool)) :=
  axes.map fun axis => (axis, fun _ => true)

private theorem constant_sum (choices : List α) (count : Nat) :
    (choices.map fun _ => count).sum = choices.length * count := by
  induction choices with
  | nil => simp
  | cons _ tail ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- The number of matching assignments is the product of the matching
orientation counts. A separate predicate is used for every component. -/
theorem multiplicity_eq_prod (axes : List (List α × (α → Bool))) :
    multiplicity axes = (axes.map fun (axis, accepts) => (axis.filter accepts).length).prod := by
  induction axes with
  | nil => rfl
  | cons axis rest ih =>
    rcases axis with ⟨axis, accepts⟩
    simp only [multiplicity, matchingAssignments, List.length_flatMap, List.map_cons,
      List.prod_cons, List.length_map]
    rw [constant_sum]
    exact congrArg ((axis.filter accepts).length * ·) ih

/-- With unique lists of component orientations, every choice of
orientations occurs at most once. -/
theorem matching_assignments_nodup (axes : List (List α × (α → Bool)))
    (unique : ∀ axis ∈ axes, axis.1.Nodup) : (matchingAssignments axes).Nodup := by
  induction axes with
  | nil => simp [matchingAssignments]
  | cons axis rest ih =>
    rcases axis with ⟨axis, accepts⟩
    have tailUnique := ih (fun group mem => unique group (.tail _ mem))
    have headUnique := (unique (axis, accepts) (List.mem_cons_self)).filter accepts
    change ((axis.filter accepts).flatMap
      (fun choice => (matchingAssignments rest).map (choice :: ·))).Nodup
    generalize axis.filter accepts = bits at headUnique ⊢
    induction bits with
    | nil => simp
    | cons first others byTail =>
      change (first :: others).Nodup at headUnique
      rw [List.nodup_cons] at headUnique
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨List.pairwise_map.mpr (tailUnique.imp (fun different same =>
        different (List.cons.inj same).2)), byTail headUnique.2, ?_⟩
      intro a memberA b memberB equal
      obtain ⟨_, _, ea⟩ := List.mem_map.mp memberA
      obtain ⟨right, hr, memberRight⟩ := List.mem_flatMap.mp memberB
      obtain ⟨_, _, eb⟩ := List.mem_map.mp memberRight
      exact headUnique.1 ((List.cons.inj (ea.trans (equal.trans eb.symm))).1.symm ▸ hr)

/-- Untouched components contribute the product of their orientation
counts to every tuple, including tuples with no matching assignment. -/
theorem full_multiplicity_eq_semilocal_mul (touched : List (List α × (α → Bool)))
    (untouched : List (List α)) :
    multiplicity (touched ++ unrestrictedAxes untouched) =
      multiplicity touched * (untouched.map List.length).prod := by
  rw [multiplicity_eq_prod, List.map_append, List.prod_append, multiplicity_eq_prod]
  have unrestricted (axis : List α) : axis.filter (fun _ => true) = axis :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp [unrestrictedAxes, Function.comp_def, unrestricted]

private theorem positive_orientation_product (axes : List (List α))
    (nonempty : ∀ axis ∈ axes, axis ≠ []) : 0 < (axes.map List.length).prod := by
  induction axes with
  | nil => exact Nat.zero_lt_one
  | cons axis tail ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (List.length_pos_iff.mpr (nonempty axis List.mem_cons_self))
      (ih (fun axis mem => nonempty axis (List.mem_cons_of_mem _ mem)))

/-- Exact common cancellation across tuple frequencies. A positive
orientation count in each untouched component makes the scale nonzero. -/
theorem full_multiplicities_share_positive_factor (untouched : List (List α))
    (nonempty : ∀ axis ∈ untouched, axis ≠ []) :
    ∃ factor : Nat, 0 < factor ∧ ∀ touched : List (List α × (α → Bool)),
      multiplicity (touched ++ unrestrictedAxes untouched) = multiplicity touched * factor :=
  ⟨(untouched.map List.length).prod, positive_orientation_product untouched nonempty,
    fun touched => full_multiplicity_eq_semilocal_mul touched untouched⟩

/-- The ratio identity is expressed without division, so it also holds for
zero counts. On the support it gives equality of the ratios in Theorem 5.1. -/
theorem relative_multiplicities_eq (touchedA touchedB : List (List α × (α → Bool)))
    (untouched : List (List α)) :
    multiplicity (touchedA ++ unrestrictedAxes untouched) * multiplicity touchedB =
      multiplicity (touchedB ++ unrestrictedAxes untouched) * multiplicity touchedA := by
  rw [full_multiplicity_eq_semilocal_mul, full_multiplicity_eq_semilocal_mul]
  ac_rfl

namespace Figure2

open OpenCausalScience.Papers.NandyEtAl2017.JointIDA.Figure2

/-- The three joint tuples occur once each. Projecting onto treatment 1
counts the empty set once and the parent set `{3}` twice. -/
theorem figure2_counts :
    let joints := representatives.map fun G => (parentList G one, parentList G two)
    joints.count ([], [three]) = 1 ∧ joints.count ([three], []) = 1 ∧
      joints.count ([three], [three]) = 1 ∧
      (joints.map Prod.fst).count [] = 1 ∧ (joints.map Prod.fst).count [three] = 2 := by
  decide

end Figure2
end
end OpenCausalScience.Papers.NandyEtAl2017.RelativeMultiplicities
