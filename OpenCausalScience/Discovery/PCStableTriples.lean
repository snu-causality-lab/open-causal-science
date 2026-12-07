module
public import OpenCausalScience.Discovery.PCStable

/-! # Conservative and majority-rule decisions on unshielded triples

Colombo and Maathuis (JMLR 15, 2014),
[Section 4.2](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=14) and
[Theorem 5](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=15),
following the conservative PC of Ramsey, Zhang and Spirtes (UAI 2006, step S3').

For an unshielded triple `(x, m, y)` of a graph `C`, the separating sets are
the sets `Y ⊆ adj(C, x)` or `Y ⊆ adj(C, y)` declared independent by the table,
each set counted once. CPC calls the triple unambiguous if at least one
separating set exists and `m` lies in all or in none of them, and a
v-structure if it lies in none. MPC calls it unambiguous if at least one
separating set exists and `m` lies in other than exactly half of them, and a
v-structure if it lies in fewer than half.

A decision computed from any enumeration of the candidate sets agrees with
the canonical one; for MPC the enumeration must list each set once. Combined
with the order-free skeleton of PC-stable, the decisions do not depend on the
schedule. The decisions of `(x, m, y)` and `(y, m, x)` agree when the table is
symmetric in the endpoints. The decision rule of PC itself reads the stored
separating set and can depend on the schedule.
-/

namespace OpenCausalScience.Discovery.PCStableTriples

open OpenCausalScience.Discovery.PCStable

open OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton (Oracle)

@[expose] public section

variable {n : Nat}

inductive TripleDecision where
  | vStructure
  | nonCollider
  | ambiguous
  deriving DecidableEq, Repr

/-- `x - m - y` with `x` and `y` distinct and nonadjacent. -/
def unshielded (C : Skeleton n) (x m y : Fin n) : Bool :=
  C x m && C m y && !C x y && x != y

/-- `Y ⊆ adj(C, x)` or `Y ⊆ adj(C, y)`. -/
def InFamily (C : Skeleton n) (x y : Fin n) (Y : VertexSet n) : Prop :=
  (∀ v, Y v = true → C x v = true) ∨ (∀ v, Y v = true → C y v = true)

def familyTest (C : Skeleton n) (x y : Fin n) (Y : VertexSet n) : Bool :=
  (List.finRange n).all (fun v => !Y v || C x v) || (List.finRange n).all (fun v => !Y v || C y v)

private theorem all_subset_iff {Y : VertexSet n} {row : Fin n → Bool} :
    (List.finRange n).all (fun v => !Y v || row v) = true ↔ ∀ v, Y v = true → row v = true := by
  rw [List.all_eq_true]
  refine ⟨fun h v hv => ?_, fun h v _ => ?_⟩
  · simpa [hv] using h v (List.mem_finRange v)
  · cases hY : Y v with
    | false => rfl
    | true => simp [h v hY]

theorem familyTest_iff {C : Skeleton n} {x y : Fin n} {Y : VertexSet n} :
    familyTest C x y Y = true ↔ InFamily C x y Y := by
  unfold familyTest InFamily
  rw [Bool.or_eq_true, all_subset_iff, all_subset_iff]

/-- The candidate sets of `(x, y)`, each listed once in the canonical order. -/
def familyList (C : Skeleton n) (x y : Fin n) : List (VertexSet n) :=
  (allSets n).filter (familyTest C x y)

theorem mem_familyList {C : Skeleton n} {x y : Fin n} {Y : VertexSet n} :
    Y ∈ familyList C x y ↔ InFamily C x y Y := by
  rw [familyList, List.mem_filter, familyTest_iff]
  exact ⟨And.right, fun h => ⟨mem_allSets Y, h⟩⟩

theorem familyList_nodup (C : Skeleton n) (x y : Fin n) : (familyList C x y).Nodup :=
  (allSets_nodup n).sublist List.filter_sublist

/-- CPC on an enumeration of the candidate sets. -/
def cpcOfList (table : Oracle n) (x m y : Fin n) (sets : List (VertexSet n)) : TripleDecision :=
  if (sets.filter (table x y)).isEmpty then .ambiguous
  else if (sets.filter (table x y)).all (fun Y => !Y m) then .vStructure
  else if (sets.filter (table x y)).all (fun Y => Y m) then .nonCollider
  else .ambiguous

/-- MPC on an enumeration of the candidate sets. -/
def mpcOfList (table : Oracle n) (x m y : Fin n) (sets : List (VertexSet n)) : TripleDecision :=
  if (sets.filter (table x y)).length = 0 then .ambiguous
  else if 2 * (sets.filter (table x y)).countP (fun Y => Y m) < (sets.filter (table x y)).length
    then .vStructure
  else if (sets.filter (table x y)).length < 2 * (sets.filter (table x y)).countP (fun Y => Y m)
    then .nonCollider
  else .ambiguous

def cpcDecision (table : Oracle n) (C : Skeleton n) (x m y : Fin n) : TripleDecision :=
  cpcOfList table x m y (familyList C x y)

def mpcDecision (table : Oracle n) (C : Skeleton n) (x m y : Fin n) : TripleDecision :=
  mpcOfList table x m y (familyList C x y)

/-! ## Independence of the enumeration -/

theorem cpcOfList_congr {table : Oracle n} {x m y : Fin n} {l₁ l₂ : List (VertexSet n)}
    (same : ∀ Y, Y ∈ l₁ ↔ Y ∈ l₂) : cpcOfList table x m y l₁ = cpcOfList table x m y l₂ := by
  have mem : ∀ Y, Y ∈ l₁.filter (table x y) ↔ Y ∈ l₂.filter (table x y) := by
    intro Y
    rw [List.mem_filter, List.mem_filter, same Y]
  have empty : (l₁.filter (table x y)).isEmpty = (l₂.filter (table x y)).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem]
  have all (p : VertexSet n → Bool) :
      (l₁.filter (table x y)).all p = (l₂.filter (table x y)).all p := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem]
  unfold cpcOfList
  rw [empty, all, all]

theorem mpcOfList_congr {table : Oracle n} {x m y : Fin n} {l₁ l₂ : List (VertexSet n)}
    (d₁ : l₁.Nodup) (d₂ : l₂.Nodup) (same : ∀ Y, Y ∈ l₁ ↔ Y ∈ l₂) :
    mpcOfList table x m y l₁ = mpcOfList table x m y l₂ := by
  have perm := ((List.perm_ext_iff_of_nodup d₁ d₂).mpr same).filter (table x y)
  unfold mpcOfList
  rw [perm.length_eq, perm.countP_eq]

/-- CPC decisions do not depend on the order or on repetitions of the enumeration. -/
theorem cpcOfList_eq_cpcDecision {table : Oracle n} {C : Skeleton n} {x m y : Fin n}
    {sets : List (VertexSet n)} (members : ∀ Y, Y ∈ sets ↔ InFamily C x y Y) :
    cpcOfList table x m y sets = cpcDecision table C x m y :=
  cpcOfList_congr fun Y => (members Y).trans mem_familyList.symm

/-- MPC decisions do not depend on the order of a duplicate-free enumeration. -/
theorem mpcOfList_eq_mpcDecision {table : Oracle n} {C : Skeleton n} {x m y : Fin n}
    {sets : List (VertexSet n)} (nodup : sets.Nodup) (members : ∀ Y, Y ∈ sets ↔ InFamily C x y Y) :
    mpcOfList table x m y sets = mpcDecision table C x m y :=
  mpcOfList_congr nodup (familyList_nodup C x y) fun Y => (members Y).trans mem_familyList.symm

/-! ## The decisions in terms of separating sets -/

def Separating (table : Oracle n) (C : Skeleton n) (x y : Fin n) (Y : VertexSet n) : Prop :=
  InFamily C x y Y ∧ table x y Y = true

private theorem mem_seps {table : Oracle n} {C : Skeleton n} {x y : Fin n} {Y : VertexSet n} :
    Y ∈ (familyList C x y).filter (table x y) ↔ Separating table C x y Y := by
  rw [List.mem_filter, mem_familyList]
  rfl

private theorem seps_isEmpty {table : Oracle n} {C : Skeleton n} {x y : Fin n} :
    ((familyList C x y).filter (table x y)).isEmpty = true ↔ ∀ Y, ¬ Separating table C x y Y := by
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_seps]

private theorem seps_all {table : Oracle n} {C : Skeleton n} {x y : Fin n}
    {p : VertexSet n → Bool} :
    ((familyList C x y).filter (table x y)).all p = true ↔
      ∀ Y, Separating table C x y Y → p Y = true := by
  rw [List.all_eq_true]
  simp only [mem_seps]

theorem cpcDecision_eq_vStructure_iff {table : Oracle n} {C : Skeleton n} {x m y : Fin n} :
    cpcDecision table C x m y = .vStructure ↔
      (∃ Y, Separating table C x y Y) ∧ ∀ Y, Separating table C x y Y → Y m = false := by
  unfold cpcDecision cpcOfList
  by_cases empty : ((familyList C x y).filter (table x y)).isEmpty = true
  · rw [ite_eq_left empty]
    simp only [reduceCtorEq, false_iff, not_and]
    intro ⟨Y, sep⟩
    exact absurd sep (seps_isEmpty.mp empty Y)
  · rw [ite_eq_right empty]
    have exists_sep : ∃ Y, Separating table C x y Y :=
      Classical.byContradiction fun none => empty (seps_isEmpty.mpr fun Y sep => none ⟨Y, sep⟩)
    by_cases allNot : ((familyList C x y).filter (table x y)).all (fun Y => !Y m) = true
    · rw [ite_eq_left allNot]
      simp only [true_iff]
      exact ⟨exists_sep, fun Y sep => by simpa using seps_all.mp allNot Y sep⟩
    · rw [ite_eq_right allNot]
      have notAll : ¬ ∀ Y, Separating table C x y Y → Y m = false := fun h =>
        allNot (seps_all.mpr fun Y sep => by simp [h Y sep])
      split <;> simp only [reduceCtorEq, false_iff, not_and] <;> exact fun _ => notAll

theorem cpcDecision_eq_nonCollider_iff {table : Oracle n} {C : Skeleton n} {x m y : Fin n} :
    cpcDecision table C x m y = .nonCollider ↔
      (∃ Y, Separating table C x y Y) ∧ ∀ Y, Separating table C x y Y → Y m = true := by
  unfold cpcDecision cpcOfList
  by_cases empty : ((familyList C x y).filter (table x y)).isEmpty = true
  · rw [ite_eq_left empty]
    simp only [reduceCtorEq, false_iff, not_and]
    intro ⟨Y, sep⟩
    exact absurd sep (seps_isEmpty.mp empty Y)
  · rw [ite_eq_right empty]
    have exists_sep : ∃ Y, Separating table C x y Y :=
      Classical.byContradiction fun none => empty (seps_isEmpty.mpr fun Y sep => none ⟨Y, sep⟩)
    obtain ⟨Y₀, sep₀⟩ := exists_sep
    by_cases allNot : ((familyList C x y).filter (table x y)).all (fun Y => !Y m) = true
    · rw [ite_eq_left allNot]
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ all
      have h₁ := all Y₀ sep₀
      have h₂ : Y₀ m = false := by simpa using seps_all.mp allNot Y₀ sep₀
      rw [h₁] at h₂
      cases h₂
    · rw [ite_eq_right allNot]
      by_cases allIn : ((familyList C x y).filter (table x y)).all (fun Y => Y m) = true
      · rw [ite_eq_left allIn]
        simp only [true_iff]
        exact ⟨⟨Y₀, sep₀⟩, seps_all.mp allIn⟩
      · rw [ite_eq_right allIn]
        simp only [reduceCtorEq, false_iff, not_and]
        exact fun _ all => allIn (seps_all.mpr all)

theorem cpcDecision_eq_ambiguous_iff {table : Oracle n} {C : Skeleton n} {x m y : Fin n} :
    cpcDecision table C x m y = .ambiguous ↔
      (∀ Y, ¬ Separating table C x y Y) ∨
        ((∃ Y, Separating table C x y Y ∧ Y m = true) ∧
          ∃ Y, Separating table C x y Y ∧ Y m = false) := by
  have v := cpcDecision_eq_vStructure_iff (table := table) (C := C) (x := x) (m := m) (y := y)
  have c := cpcDecision_eq_nonCollider_iff (table := table) (C := C) (x := x) (m := m) (y := y)
  cases h : cpcDecision table C x m y with
  | vStructure =>
    obtain ⟨⟨Y, sep⟩, none⟩ := v.mp h
    refine ⟨(fun eq => nomatch eq), ?_⟩
    rintro (all | ⟨⟨Z, sepZ, hZ⟩, _⟩)
    · exact absurd sep (all Y)
    · rw [none Z sepZ] at hZ
      cases hZ
  | nonCollider =>
    obtain ⟨⟨Y, sep⟩, all⟩ := c.mp h
    refine ⟨(fun eq => nomatch eq), ?_⟩
    rintro (none | ⟨_, ⟨Z, sepZ, hZ⟩⟩)
    · exact absurd sep (none Y)
    · rw [all Z sepZ] at hZ
      cases hZ
  | ambiguous =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rw [h] at v c
    by_cases some : ∃ Y, Separating table C x y Y
    · refine .inr ⟨?_, ?_⟩
      · apply Classical.byContradiction
        intro none
        have := v.mpr ⟨some, fun Y sep => Bool.eq_false_iff.mpr fun hY => none ⟨Y, sep, hY⟩⟩
        cases this
      · apply Classical.byContradiction
        intro none
        have := c.mpr ⟨some, fun Y sep => Classical.byContradiction fun hY =>
          none ⟨Y, sep, Bool.eq_false_iff.mpr hY⟩⟩
        cases this
    · exact .inl fun Y sep => some ⟨Y, sep⟩

/-! ## Majority rule versus the conservative rule -/

/-- Every CPC v-structure is an MPC v-structure (Section 4.2). -/
theorem mpcOfList_of_cpcOfList_vStructure {table : Oracle n} {x m y : Fin n}
    {sets : List (VertexSet n)} (h : cpcOfList table x m y sets = .vStructure) :
    mpcOfList table x m y sets = .vStructure := by
  unfold cpcOfList at h
  unfold mpcOfList
  by_cases empty : (sets.filter (table x y)).isEmpty = true
  · rw [ite_eq_left empty] at h
    cases h
  · rw [ite_eq_right empty] at h
    by_cases allNot : (sets.filter (table x y)).all (fun Y => !Y m) = true
    · have zero : (sets.filter (table x y)).countP (fun Y => Y m) = 0 := by
        rw [List.countP_eq_zero]
        intro Y mem hY
        have := List.all_eq_true.mp allNot Y mem
        simp [hY] at this
      have pos : (sets.filter (table x y)).length ≠ 0 := by
        intro len
        apply empty
        rw [List.isEmpty_iff]
        exact List.eq_nil_of_length_eq_zero len
      rw [ite_eq_right pos, zero, ite_eq_left (by omega)]
    · rw [ite_eq_right allNot] at h
      split at h <;> cases h

/-- Every CPC non-collider is an MPC non-collider (Section 4.2). -/
theorem mpcOfList_of_cpcOfList_nonCollider {table : Oracle n} {x m y : Fin n}
    {sets : List (VertexSet n)} (h : cpcOfList table x m y sets = .nonCollider) :
    mpcOfList table x m y sets = .nonCollider := by
  unfold cpcOfList at h
  unfold mpcOfList
  by_cases empty : (sets.filter (table x y)).isEmpty = true
  · rw [ite_eq_left empty] at h
    cases h
  · rw [ite_eq_right empty] at h
    have pos : (sets.filter (table x y)).length ≠ 0 := by
      intro len
      apply empty
      rw [List.isEmpty_iff]
      exact List.eq_nil_of_length_eq_zero len
    by_cases allNot : (sets.filter (table x y)).all (fun Y => !Y m) = true
    · rw [ite_eq_left allNot] at h
      cases h
    · rw [ite_eq_right allNot] at h
      by_cases allIn : (sets.filter (table x y)).all (fun Y => Y m) = true
      · have full : (sets.filter (table x y)).countP (fun Y => Y m) =
            (sets.filter (table x y)).length := by
          rw [List.countP_eq_length]
          exact List.all_eq_true.mp allIn
        rw [ite_eq_right pos, full, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right allIn] at h
        cases h

theorem mpcDecision_of_cpcDecision_vStructure {table : Oracle n} {C : Skeleton n} {x m y : Fin n}
    (h : cpcDecision table C x m y = .vStructure) : mpcDecision table C x m y = .vStructure :=
  mpcOfList_of_cpcOfList_vStructure h

theorem mpcDecision_of_cpcDecision_nonCollider {table : Oracle n} {C : Skeleton n} {x m y : Fin n}
    (h : cpcDecision table C x m y = .nonCollider) : mpcDecision table C x m y = .nonCollider :=
  mpcOfList_of_cpcOfList_nonCollider h

/-- MPC agrees with CPC on every triple that CPC decides. -/
theorem mpcDecision_eq_of_cpcDecision_ne_ambiguous {table : Oracle n} {C : Skeleton n}
    {x m y : Fin n} (decided : cpcDecision table C x m y ≠ .ambiguous) :
    mpcDecision table C x m y = cpcDecision table C x m y := by
  cases h : cpcDecision table C x m y with
  | vStructure => exact mpcDecision_of_cpcDecision_vStructure h
  | nonCollider => exact mpcDecision_of_cpcDecision_nonCollider h
  | ambiguous => exact (decided h).elim

/-! ## Exchanging the endpoints -/

theorem unshielded_swap {C : Skeleton n} (symm : Symmetric C) (x m y : Fin n) :
    unshielded C x m y = unshielded C y m x := by
  unfold unshielded
  rw [symm x m, symm m y, symm x y, bne_comm]
  cases C m x <;> cases C y m <;> cases C y x <;> cases (y != x) <;> rfl

private theorem familyList_swap (C : Skeleton n) (x y : Fin n) :
    familyList C x y = familyList C y x := by
  unfold familyList familyTest
  exact List.filter_congr fun _ _ => Bool.or_comm _ _

/-- With a table symmetric in the endpoints, `(x, m, y)` and `(y, m, x)`
receive the same CPC decision. -/
theorem cpcDecision_swap {table : Oracle n} {C : Skeleton n} {x m y : Fin n}
    (symm : ∀ Y, table x y Y = table y x Y) :
    cpcDecision table C x m y = cpcDecision table C y m x := by
  unfold cpcDecision cpcOfList
  rw [familyList_swap C x y, List.filter_congr (fun Y _ => symm Y)]

theorem mpcDecision_swap {table : Oracle n} {C : Skeleton n} {x m y : Fin n}
    (symm : ∀ Y, table x y Y = table y x Y) :
    mpcDecision table C x m y = mpcDecision table C y m x := by
  unfold mpcDecision mpcOfList
  rw [familyList_swap C x y, List.filter_congr (fun Y _ => symm Y)]

/-! ## Theorem 5: the decisions of CPC- and MPC-stable are order-free -/

theorem unshielded_order_independent {table : Oracle n} {σ : Schedule n} (valid : σ.Valid)
    (levels : Nat) (x m y : Fin n) :
    unshielded (stableRun table σ levels).skeleton x m y =
      unshielded (stableSkeleton table levels) x m y := by
  rw [stableRun_skeleton valid]

/-- The CPC decision on the output of PC-stable equals the order-free decision,
for every valid schedule and every enumeration of the candidate sets. -/
theorem cpc_order_independent {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) (levels : Nat)
    {x m y : Fin n} {sets : List (VertexSet n)}
    (members : ∀ Y, Y ∈ sets ↔ InFamily (stableRun table σ levels).skeleton x y Y) :
    cpcOfList table x m y sets = cpcDecision table (stableSkeleton table levels) x m y := by
  rw [stableRun_skeleton valid] at members
  exact cpcOfList_eq_cpcDecision members

/-- The MPC decision on the output of PC-stable equals the order-free decision,
for every valid schedule and every duplicate-free enumeration of the
candidate sets. -/
theorem mpc_order_independent {table : Oracle n} {σ : Schedule n} (valid : σ.Valid) (levels : Nat)
    {x m y : Fin n} {sets : List (VertexSet n)} (nodup : sets.Nodup)
    (members : ∀ Y, Y ∈ sets ↔ InFamily (stableRun table σ levels).skeleton x y Y) :
    mpcOfList table x m y sets = mpcDecision table (stableSkeleton table levels) x m y := by
  rw [stableRun_skeleton valid] at members
  exact mpcOfList_eq_mpcDecision nodup members

/-! ## The rule of PC -/

/-- Step 2 of PC: orient an unshielded triple as a v-structure if its middle
is outside the stored separating set of its endpoints. -/
def pcCollider (s : State n) (x m y : Fin n) : Bool :=
  unshielded s.skeleton x m y && (s.sepset x y).any (fun S => !S m)

end

end OpenCausalScience.Discovery.PCStableTriples
