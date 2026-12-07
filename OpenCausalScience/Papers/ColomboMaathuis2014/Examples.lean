module
public import OpenCausalScience.Discovery.PCStableOracle
public import OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery

/-! # Examples 1, 2, 4 and 5 of Colombo and Maathuis (2014)

Colombo and Maathuis, *Order-Independent Constraint-Based Causal Structure
Learning*, JMLR 15 (2014) 3921–3962,
[Examples 1 and 2](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=9),
[Figures 2 and 3](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=11),
[Example 4](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=13) and
[Example 5](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=15).

The variables `X1, …, X5` are the vertices `0, …, 4`. The tables are the
d-separation relations of the DAGs of Figures 2(a) and 3(a), computed by the
executable d-separation search, with one erroneous independence added for
the sample versions. A variable order induces a schedule as in the source:
pairs and candidate sets are taken in lexicographic order. The facts below are
kernel computations on these finite inputs.

Example 1 and Example 4: the original adjacency step returns different
skeletons for two orders, PC-stable the same one. Example 2: the stored
separating set of a pair depends on the order, for the exact table and for
the sample table, and with the sample table the collider rule of PC then
depends on the order as well, also within PC-stable. Example 5: on the
order-free skeleton the separating sets of `(X1, X3)` are `{X2}`, `{X4}` and
`{X2, X4}`, CPC marks `(X1, X2, X3)` as ambiguous and MPC decides it as a
non-collider. Two small tables show that the majority rule needs a
duplicate-free enumeration and that exchanging the endpoints of a triple
needs a table symmetric in them.
-/

namespace OpenCausalScience.Papers.ColomboMaathuis2014.Examples

open OpenCausalScience.Discovery.PCStable OpenCausalScience.Discovery.PCStableTriples
open OpenCausalScience.Discovery.PCStableOracle
open OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton (Oracle Exact)
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery

@[expose] public section

variable {n : Nat}

/-! ## Executable d-separation tables -/

/-- The d-separation table of a DAG, computed by `DAG.dSeparated`. -/
def dSeparationTable (G : DAG n) : Oracle n :=
  fun x y S => G.dSeparated x y (toList S) == some true

theorem dSeparationTable_exact (G : DAG n) : Exact G (dSeparationTable G) := by
  intro x y S distinct xOut yOut
  have members : (toList S).contains = S := by
    funext v
    cases h : S v <;> simp [toList, h]
  unfold dSeparationTable
  rw [beq_iff_eq, dSeparated_true_iff_dSeparatedBy, members]
  unfold JungEtAl2024.StageGraph.DSeparatedBy
  exact ⟨fun h => h.2.2.2, fun h => ⟨distinct, xOut, yOut, h⟩⟩

def edgesOf (pairs : List (Nat × Nat)) (u v : Fin n) : Bool := pairs.contains (u.val, v.val)

/-- Figure 2(a). -/
def figure2a : DAG 5 where
  edge := edgesOf [(0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4)]
  rank v := v.val
  edge_increases u v h := by revert u v; decide

/-- Figure 3(a). -/
def figure3a : DAG 5 where
  edge := edgesOf [(0, 1), (1, 2), (2, 3), (0, 4), (3, 4)]
  rank v := v.val
  edge_increases u v h := by revert u v; decide

/-- The sample judgments of Example 1: those of Figure 2(a) and the erroneous
`X3 ⊥ X4 | {X1, X5}`. -/
def example1Table : Oracle 5 := fun x y S =>
  dSeparationTable figure2a x y S ||
    (((x.val == 2 && y.val == 3) || (x.val == 3 && y.val == 2)) && toList S == [0, 4])

/-- The sample judgments of Examples 2 and 5: those of Figure 3(a) and the
erroneous `X1 ⊥ X3 | {X4}`. -/
def example2Table : Oracle 5 := fun x y S =>
  dSeparationTable figure3a x y S ||
    (((x.val == 0 && y.val == 2) || (x.val == 2 && y.val == 0)) && toList S == [3])

/-- `order1(V) = (X1, X4, X2, X3, X5)`, also `order3(V)`. -/
def order1 : List (Fin 5) := [0, 3, 1, 2, 4]
/-- `order2(V) = (X1, X3, X4, X2, X5)`, also `order5(V)`. -/
def order2 : List (Fin 5) := [0, 2, 3, 1, 4]
/-- `order4(V) = (X1, X4, X3, X2, X5)`. -/
def order4 : List (Fin 5) := [0, 3, 2, 1, 4]
/-- `order6(V) = (X3, X1, X2, X4, X5)`. -/
def order6 : List (Fin 5) := [2, 0, 1, 3, 4]

private theorem orders_valid :
    (Schedule.ofOrder order1).Valid ∧ (Schedule.ofOrder order2).Valid ∧
      (Schedule.ofOrder order4).Valid ∧ (Schedule.ofOrder order6).Valid :=
  ⟨Schedule.ofOrder_valid (by decide) (by decide), Schedule.ofOrder_valid (by decide) (by decide),
    Schedule.ofOrder_valid (by decide) (by decide), Schedule.ofOrder_valid (by decide) (by decide)⟩

theorem order1_valid : (Schedule.ofOrder order1).Valid := orders_valid.1
theorem order2_valid : (Schedule.ofOrder order2).Valid := orders_valid.2.1
theorem order4_valid : (Schedule.ofOrder order4).Valid := orders_valid.2.2.1
theorem order6_valid : (Schedule.ofOrder order6).Valid := orders_valid.2.2.2

/-- The complete graph without the listed pairs. -/
def completeWithout (missing : List (Nat × Nat)) : Skeleton 5 :=
  fun x y => x != y && !(edgesOf missing x y || edgesOf missing y x)

/-- Figure 2(b): `X1 - X2`, `X2 - X4` and `X3 - X4` are missing. -/
def figure2b : Skeleton 5 := completeWithout [(0, 1), (1, 3), (2, 3)]

/-- Figure 2(c): `X1 - X2` and `X3 - X4` are missing. -/
def figure2c : Skeleton 5 := completeWithout [(0, 1), (2, 3)]

/-! ## Examples 1 and 4: skeletons -/

/-- Example 1: the original adjacency step with `order1(V)` returns Figure 2(b). -/
theorem example1_order1 :
    (liveRun example1Table (Schedule.ofOrder order1) 4).skeleton = figure2b := by
  funext x y
  revert x y
  decide +kernel

/-- Example 1: the original adjacency step with `order2(V)` returns Figure 2(c). -/
theorem example1_order2 :
    (liveRun example1Table (Schedule.ofOrder order2) 4).skeleton = figure2c := by
  funext x y
  revert x y
  decide +kernel

/-- The skeleton of the original adjacency step depends on the order. -/
theorem live_skeleton_order_dependent :
    (liveRun example1Table (Schedule.ofOrder order1) 4).skeleton ≠
      (liveRun example1Table (Schedule.ofOrder order2) 4).skeleton := by
  rw [example1_order1, example1_order2]
  intro same
  have := congrFun (congrFun same 1) 3
  revert this
  decide

/-- Example 4: PC-stable returns Figure 2(b) for both orders, and for every
other valid schedule by Theorem 3. -/
theorem example4_stable_skeleton {σ : Schedule 5} (valid : σ.Valid) :
    (stableRun example1Table σ 4).skeleton = figure2b := by
  rw [stableRun_skeleton_order_independent valid order2_valid]
  funext x y
  revert x y
  decide +kernel

/-- No later level changes these outputs. -/
theorem example1_levels {σ : Schedule 5} (valid : σ.Valid) (extra : Nat) :
    liveRun example1Table σ (4 + extra) = liveRun example1Table σ 4 ∧
      stableRun example1Table σ (4 + extra) = stableRun example1Table σ 4 :=
  ⟨liveRun_stationary valid (by decide) extra, stableRun_stationary valid (by decide) extra⟩

/-! ## Example 2: stored separating sets and the collider rule -/

/-- Example 2, oracle version: `sepset(X1, X4)` is `{X2}` with `order3(V)` and
`{X3}` with `order4(V)`, for the original adjacency step and for PC-stable. -/
theorem example2_oracle_sepsets :
    ((liveRun (dSeparationTable figure3a) (Schedule.ofOrder order1) 4).sepset 0 3).map toList =
        some [1] ∧
      ((liveRun (dSeparationTable figure3a) (Schedule.ofOrder order4) 4).sepset 0 3).map toList =
        some [2] ∧
      ((stableRun (dSeparationTable figure3a) (Schedule.ofOrder order1) 4).sepset 0 3).map toList =
        some [1] ∧
      ((stableRun (dSeparationTable figure3a) (Schedule.ofOrder order4) 4).sepset 0 3).map toList =
        some [2] := by
  decide +kernel

/-- The stored separating sets of PC-stable are not order-independent, while
its skeleton is. -/
theorem stable_sepset_order_dependent :
    (stableRun (dSeparationTable figure3a) (Schedule.ofOrder order1) 4).sepset 0 3 ≠
      (stableRun (dSeparationTable figure3a) (Schedule.ofOrder order4) 4).sepset 0 3 := by
  intro same
  have := example2_oracle_sepsets
  rw [same] at this
  rw [this.2.2.2] at this
  cases this.2.2.1

/-- Example 2, oracle version: the v-structure `X1 → X5 ← X4` is found for
every valid schedule, by the original adjacency step and by PC-stable, because
the table is exact. -/
theorem example2_oracle_vStructure {σ : Schedule 5} (valid : σ.Valid) :
    pcCollider (liveRun (dSeparationTable figure3a) σ 4) 0 4 3 = true ∧
      pcCollider (stableRun (dSeparationTable figure3a) σ 4) 0 4 3 = true := by
  have collider : UnshieldedCollider figure3a 0 4 3 :=
    ⟨by decide, fun h => by rcases h with h | h <;> exact absurd h (by decide), by decide,
      by decide⟩
  exact ⟨(liveRun_pcCollider_iff valid (dSeparationTable_exact figure3a) (by decide) 0 4 3).mpr
      collider,
    (stableRun_pcCollider_iff valid (dSeparationTable_exact figure3a) (by decide) 0 4 3).mpr
      collider⟩

/-- Example 2, sample version: `sepset(X1, X3)` is `{X4}` with `order5(V)` and
`{X2}` with `order6(V)`, for the original adjacency step and for PC-stable. -/
theorem example2_sample_sepsets :
    ((liveRun example2Table (Schedule.ofOrder order2) 4).sepset 0 2).map toList = some [3] ∧
      ((liveRun example2Table (Schedule.ofOrder order6) 4).sepset 0 2).map toList = some [1] ∧
      ((stableRun example2Table (Schedule.ofOrder order2) 4).sepset 0 2).map toList = some [3] ∧
      ((stableRun example2Table (Schedule.ofOrder order6) 4).sepset 0 2).map toList = some [1] := by
  decide +kernel

/-- With the sample table the collider rule of PC orients `X1 → X2 ← X3` for
`order5(V)` and not for `order6(V)`, in the original algorithm and in
PC-stable. -/
theorem example2_collider_order_dependent :
    pcCollider (liveRun example2Table (Schedule.ofOrder order2) 4) 0 1 2 = true ∧
      pcCollider (liveRun example2Table (Schedule.ofOrder order6) 4) 0 1 2 = false ∧
      pcCollider (stableRun example2Table (Schedule.ofOrder order2) 4) 0 1 2 = true ∧
      pcCollider (stableRun example2Table (Schedule.ofOrder order6) 4) 0 1 2 = false := by
  decide +kernel

/-- The DAG of Figure 3(a) has no collider at `X2` between `X1` and `X3`. -/
theorem figure3a_not_collider : ¬ UnshieldedCollider figure3a 0 1 2 := fun h => by
  have : figure3a.edge 2 1 = true := h.2.2.2
  revert this
  decide

/-! ## Example 5: decisions of CPC-stable and MPC-stable -/

/-- The order-free skeleton of PC-stable for the sample table of Example 2 is
the skeleton of Figure 3(a). -/
theorem example5_skeleton : stableSkeleton example2Table 4 = completeWithout
    [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)] := by
  funext x y
  revert x y
  decide +kernel

/-- Example 5: the separating sets of `(X1, X3)` among the candidate sets are
`{X2}`, `{X4}` and `{X2, X4}`; CPC marks `(X1, X2, X3)` as ambiguous and MPC
decides it as a non-collider. -/
theorem example5_decisions :
    unshielded (stableSkeleton example2Table 4) 0 1 2 = true ∧
      ((familyList (stableSkeleton example2Table 4) 0 2).filter (example2Table 0 2)).map toList =
        [[1], [3], [1, 3]] ∧
      cpcDecision example2Table (stableSkeleton example2Table 4) 0 1 2 = .ambiguous ∧
      mpcDecision example2Table (stableSkeleton example2Table 4) 0 1 2 = .nonCollider := by
  decide +kernel

/-- The decisions of Example 5 hold for every valid schedule and every
enumeration of the candidate sets, duplicate-free for MPC (Theorem 5). -/
theorem example5_every_schedule {σ : Schedule 5} (valid : σ.Valid) {sets : List (VertexSet 5)}
    (members : ∀ Y, Y ∈ sets ↔ InFamily (stableRun example2Table σ 4).skeleton 0 2 Y) :
    cpcOfList example2Table 0 1 2 sets = .ambiguous ∧
      (sets.Nodup → mpcOfList example2Table 0 1 2 sets = .nonCollider) := by
  refine ⟨?_, fun nodup => ?_⟩
  · rw [cpc_order_independent valid 4 members]
    exact example5_decisions.2.2.1
  · rw [mpc_order_independent valid 4 nodup members]
    exact example5_decisions.2.2.2

/-! ## The hypotheses of the enumeration and exchange lemmas -/

/-- The path `0 - 1 - 2`. -/
def path3 : Skeleton 3 := fun x y => (x.val + 1 == y.val) || (y.val + 1 == x.val)

/-- A table with exactly the two separating sets `∅` and `{1}` for `(0, 2)`. -/
def bothTable : Oracle 3 := fun x y _ => (x.val == 0 && y.val == 2) || (x.val == 2 && y.val == 0)

/-- The set `{1}`. -/
def middleSet : VertexSet 3 := fun v => v == 1

/-- With a repeated candidate set the majority count changes: the canonical
MPC decision is ambiguous, while the list `[∅, {1}, {1}]` gives a
non-collider. The CPC decision is unaffected. -/
theorem mpc_needs_duplicate_free :
    mpcDecision bothTable path3 0 1 2 = .ambiguous ∧
      mpcOfList bothTable 0 1 2 [fun _ => false, middleSet, middleSet] = .nonCollider ∧
      cpcOfList bothTable 0 1 2 [fun _ => false, middleSet, middleSet] =
        cpcDecision bothTable path3 0 1 2 := by
  decide +kernel

/-- A table that is not symmetric in the endpoints: `(0, 2)` is separated only
by `∅` and `(2, 0)` only by `{1}`. -/
def asymmetricTable : Oracle 3 := fun x y S =>
  (x.val == 0 && y.val == 2 && !S 1) || (x.val == 2 && y.val == 0 && S 1)

/-- Without symmetry the two orders of an unshielded triple can receive
different decisions. -/
theorem decision_needs_symmetry :
    cpcDecision asymmetricTable path3 0 1 2 = .vStructure ∧
      cpcDecision asymmetricTable path3 2 1 0 = .nonCollider := by
  decide +kernel

end

end OpenCausalScience.Papers.ColomboMaathuis2014.Examples
