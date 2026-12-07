module
public import OpenCausalScience.Discovery.PCStableOracle

/-! # Order-independent skeletons and v-structure decisions

Colombo and Maathuis, *Order-Independent Constraint-Based Causal Structure
Learning*, JMLR 15 (2014) 3921–3962,
[Theorems 2 and 3](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=12),
[Section 4.2 and Theorem 4](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=14)
and [Theorem 5](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=15).

The sample version is modelled by an arbitrary Boolean table of
conditional-independence judgments. A schedule fixes the order of the pairs
and of the candidate sets at every level (`Schedule.Valid`). The skeleton of
PC-stable, the sizes of its stored separating sets and its unshielded triples
are the same for all valid schedules; the stored sets themselves are not (see
`Examples`). The CPC and MPC decisions read the table on all candidate sets
and are therefore order-free, for MPC when each candidate set is counted
once. The oracle version is an exact table: PC-stable then returns the
skeleton and the unshielded colliders of the DAG, and every unshielded triple
is decided correctly by CPC and MPC. The orientation rules and the CPDAG
conclusion of Theorems 2 and 4 are not formalized here.
-/

namespace OpenCausalScience.Papers.ColomboMaathuis2014.OrderIndependence

open OpenCausalScience.Discovery.PCStable OpenCausalScience.Discovery.PCStableTriples
open OpenCausalScience.Discovery.PCStableOracle
open OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton (Oracle Exact)
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence

@[expose] public section

variable {n : Nat}

/-- Theorem 3: for any table, the skeleton after every level of PC-stable is
the same for all valid schedules. -/
theorem skeleton_order_independent {table : Oracle n} {σ τ : Schedule n} (validσ : σ.Valid)
    (validτ : τ.Valid) (levels : Nat) :
    (stableRun table σ levels).skeleton = (stableRun table τ levels).skeleton :=
  stableRun_skeleton_order_independent validσ validτ levels

/-- Theorem 3 with the stopping rule of line 18 of Algorithm 4.1. The rule is
evaluated on the order-free graphs `stableSkeleton`; once it holds, later
levels change nothing, so the returned skeleton is order-free. -/
theorem stopped_skeleton_order_independent {table : Oracle n} {σ τ : Schedule n}
    (validσ : σ.Valid) (validτ : τ.Valid) {level : Nat} (stops : StopsAfter table level)
    (extra : Nat) :
    (stableRun table σ (level + 1 + extra)).skeleton =
      (stableRun table τ (level + 1)).skeleton := by
  rw [stableRun_eq_of_stopsAfter validσ stops extra, skeleton_order_independent validσ validτ]

/-- Whether a pair has a stored separating set, and its size, do not depend on
the schedule. The set itself can (Example 2). -/
theorem sepset_size_order_independent {table : Oracle n} {σ τ : Schedule n} (validσ : σ.Valid)
    (validτ : τ.Valid) (levels : Nat) (x y : Fin n) :
    ((stableRun table σ levels).sepset x y = none ↔ (stableRun table τ levels).sepset x y = none) ∧
      ∀ S T, (stableRun table σ levels).sepset x y = some S →
        (stableRun table τ levels).sepset x y = some T → card S = card T :=
  ⟨stableRun_sepset_none_order_independent validσ validτ levels x y,
    fun _ _ hS hT => stableRun_sepset_card_order_independent validσ validτ levels hS hT⟩

/-- Theorem 5: for two valid schedules PC-stable has the same unshielded
triples; on each, the CPC decision is the same for all enumerations of the
candidate sets, and the MPC decision for all duplicate-free enumerations. -/
theorem vStructure_decisions_order_independent {table : Oracle n} {σ τ : Schedule n}
    (validσ : σ.Valid) (validτ : τ.Valid) (levels : Nat) (x m y : Fin n)
    {setsσ setsτ : List (VertexSet n)}
    (membersσ : ∀ Y, Y ∈ setsσ ↔ InFamily (stableRun table σ levels).skeleton x y Y)
    (membersτ : ∀ Y, Y ∈ setsτ ↔ InFamily (stableRun table τ levels).skeleton x y Y) :
    unshielded (stableRun table σ levels).skeleton x m y =
        unshielded (stableRun table τ levels).skeleton x m y ∧
      cpcOfList table x m y setsσ = cpcOfList table x m y setsτ ∧
      (setsσ.Nodup → setsτ.Nodup →
        mpcOfList table x m y setsσ = mpcOfList table x m y setsτ) := by
  refine ⟨by rw [skeleton_order_independent validσ validτ], ?_, fun dσ dτ => ?_⟩
  · rw [cpc_order_independent validσ levels membersσ, cpc_order_independent validτ levels membersτ]
  · rw [mpc_order_independent validσ levels dσ membersσ,
      mpc_order_independent validτ levels dτ membersτ]

/-- Section 4.2: every triple that CPC decides receives the same decision from
MPC, so CPC is the more conservative rule. -/
theorem mpc_agrees_where_cpc_decides {table : Oracle n} {C : Skeleton n} {x m y : Fin n}
    (decided : cpcDecision table C x m y ≠ .ambiguous) :
    mpcDecision table C x m y = cpcDecision table C x m y :=
  mpcDecision_eq_of_cpcDecision_ne_ambiguous decided

/-- Theorem 2, skeleton and v-structures: with an exact table and every valid
schedule, PC-stable returns the skeleton of the DAG, and the collider rule with
the stored separating sets finds exactly its unshielded colliders. -/
theorem oracle_skeleton_and_colliders {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels) :
    (stableRun table σ levels).skeleton = skeletonOf G ∧
      ∀ x m y, pcCollider (stableRun table σ levels) x m y = true ↔ UnshieldedCollider G x m y :=
  ⟨stableRun_skeleton_eq_skeletonOf valid (markovTable_of_exact exact)
    (adjacencyFaithful_of_exact exact) enough, stableRun_pcCollider_iff valid exact enough⟩

/-- The same for PC-stable with the stopping rule of Algorithm 4.1. -/
theorem oracle_skeleton_and_colliders_with_stopping {G : DAG n} {table : Oracle n}
    {σ : Schedule n} (valid : σ.Valid) (exact : Exact G table) {level : Nat}
    (stops : StopsAfter table level) :
    (stableRun table σ (level + 1)).skeleton = skeletonOf G ∧
      ∀ x m y, pcCollider (stableRun table σ (level + 1)) x m y = true ↔
        UnshieldedCollider G x m y := by
  rw [stableRun_stopped_eq valid stops]
  exact oracle_skeleton_and_colliders valid exact (Nat.le_max_right _ _)

/-- Theorem 4, v-structures: with an exact table every unshielded triple of the
output of PC-stable is unambiguous for CPC and MPC, and each rule decides it
as a v-structure exactly when it is an unshielded collider of the DAG. -/
theorem oracle_triple_decisions {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels)
    {x m y : Fin n} (triple : unshielded (stableRun table σ levels).skeleton x m y = true) :
    cpcDecision table (stableRun table σ levels).skeleton x m y ≠ .ambiguous ∧
      mpcDecision table (stableRun table σ levels).skeleton x m y =
        cpcDecision table (stableRun table σ levels).skeleton x m y ∧
      (cpcDecision table (stableRun table σ levels).skeleton x m y = .vStructure ↔
        UnshieldedCollider G x m y) := by
  rw [stableRun_skeleton_eq_skeletonOf valid (markovTable_of_exact exact)
    (adjacencyFaithful_of_exact exact) enough] at triple ⊢
  have decided := cpcDecision_ne_ambiguous_of_exact exact triple
  exact ⟨decided, mpcDecision_eq_of_cpcDecision_ne_ambiguous decided,
    cpcDecision_vStructure_iff_of_exact exact triple⟩

end

end OpenCausalScience.Papers.ColomboMaathuis2014.OrderIndependence
