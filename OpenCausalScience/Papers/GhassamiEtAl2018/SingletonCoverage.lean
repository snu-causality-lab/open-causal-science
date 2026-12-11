module
public import OpenCausalScience.Papers.GhassamiEtAl2018.BudgetedOrientation

/-! Ghassami et al. (2018), Eq. (1), Lemma 2 and Theorem 1.

The implication from the graph-level union identity to diminishing returns
is general. The tree-path check uses cut-signature filtering to test the
union identity directly on a finite observational class.

* https://proceedings.mlr.press/v80/ghassami18a.html
* https://proceedings.mlr.press/v80/ghassami18a/ghassami18a-supp.pdf
-/

namespace OpenCausalScience.Papers.GhassamiEtAl2018.SingletonCoverage

open OpenCausalScience
open BudgetedOrientation

@[expose] public section

variable {n : Nat}

/-- The newly oriented edges of the union of two lists of singleton experiments
are the union of the newly oriented edges of the two experiment lists. -/
def UnionIdentity (candidates : List (DAG n)) (truth : DAG n) : Prop :=
  ∀ left right u v,
    newlyDetermined candidates (left ++ right) truth u v =
      (newlyDetermined candidates left truth u v || newlyDetermined candidates right truth u v)

/-- One direction of Lemma 2 follows from monotonicity for any search universe. -/
theorem resolved_union_included (candidates : List (DAG n)) (truth : DAG n)
    (left right : List (Fin n)) (u v : Fin n)
    (resolved : (newlyDetermined candidates left truth u v ||
      newlyDetermined candidates right truth u v) = true) :
    newlyDetermined candidates (left ++ right) truth u v = true := by
  rcases Bool.or_eq_true_iff.mp resolved with known | known
  · exact newly_determined_mono (fun _ member => List.mem_append_left _ member) known
  · exact newly_determined_mono (fun _ member => List.mem_append_right _ member) known

private theorem sum_map_add_le {α : Type} {a b c d : α → Nat} (values : List α)
    (bound : ∀ x ∈ values, a x + b x ≤ c x + d x) :
    (values.map a).sum + (values.map b).sum ≤ (values.map c).sum + (values.map d).sum := by
  induction values with
  | nil => simp
  | cons first rest ih =>
    have firstBound := bound first List.mem_cons_self
    have restBound := ih fun x member => bound x (List.mem_cons_of_mem _ member)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Theorem 1's fixed-DAG calculation from the union identity and monotonicity.
The inequality is written without subtraction. -/
theorem direction_count_diminishing_returns_of_union (candidates : List (DAG n)) (truth : DAG n)
    (union : UnionIdentity candidates truth) {before after : List (Fin n)}
    (included : ∀ v ∈ before, v ∈ after) (target : Fin n) :
    directionCount candidates (after ++ [target]) truth + directionCount candidates before truth ≤
      directionCount candidates (before ++ [target]) truth + directionCount candidates after truth := by
  unfold directionCount
  apply sum_map_add_le
  rintro ⟨u, v⟩ _
  simp only
  rw [union after [target] u v, union before [target] u v]
  have mono := newly_determined_mono (truth := truth) (candidates := candidates) (u := u) (v := v) included
  cases hBefore : newlyDetermined candidates before truth u v <;>
    cases hAfter : newlyDetermined candidates after truth u v <;>
    cases hTarget : newlyDetermined candidates [target] truth u v <;>
    simp_all

/-- Equation (1) uses the same class-size denominator for all target sets.
The sum of the fixed-DAG inequalities gives this numerator inequality. -/
theorem direction_count_sum_diminishing_returns_of_union (candidates : List (DAG n))
    (union : ∀ truth ∈ candidates, UnionIdentity candidates truth) {before after : List (Fin n)}
    (included : ∀ v ∈ before, v ∈ after) (target : Fin n) :
    directionCountSum candidates (after ++ [target]) + directionCountSum candidates before ≤
      directionCountSum candidates (before ++ [target]) + directionCountSum candidates after := by
  unfold directionCountSum
  exact sum_map_add_le candidates fun truth member =>
    direction_count_diminishing_returns_of_union candidates truth (union truth member) included target

/-- Absolute distance along the three-vertex undirected path. -/
def pathDistance (u v : Fin 3) : Nat := max u.val v.val - min u.val v.val

def pathFromRoot (root : Fin 3) : DAG 3 where
  rank := pathDistance root
  edge u v := (pathDistance u v == 1) && decide (pathDistance root u < pathDistance root v)
  edge_increases _ _ h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

def pathClass : List (DAG 3) := (List.finRange 3).map pathFromRoot

def targets (mask : Fin 8) : List (Fin 3) :=
  (List.finRange 3).filter fun v => mask.val.testBit v.val

/-- Lemma 2 on the path, tested for each ordered pair of possible target
sets, each ground-truth root, and each ordered edge. -/
theorem path_union (truth : Fin 3) (left right : Fin 8) (u v : Fin 3) :
    newlyDetermined pathClass (targets left ++ targets right) (pathFromRoot truth) u v =
      (newlyDetermined pathClass (targets left) (pathFromRoot truth) u v ||
       newlyDetermined pathClass (targets right) (pathFromRoot truth) u v) := by
  revert truth left right u v
  decide +kernel

/-- The Eq. (1) numerator has diminishing returns on the three-vertex path. -/
theorem path_diminishing_returns (before after : Fin 8) (target : Fin 3)
    (included : ∀ v : Fin 3, v ∈ targets before → v ∈ targets after) :
    directionCountSum pathClass (targets after ++ [target]) +
        directionCountSum pathClass (targets before) ≤
      directionCountSum pathClass (targets before ++ [target]) +
        directionCountSum pathClass (targets after) := by
  revert before after target included
  decide +kernel

def pathNumerators : List Nat :=
  (List.finRange 8).map fun mask => directionCountSum pathClass (targets mask)

/-- The exact uniform means have these numerators and denominator three. -/
theorem path_numerators : pathNumerators = [0, 4, 6, 6, 4, 6, 6, 6] := by
  decide +kernel

end
end OpenCausalScience.Papers.GhassamiEtAl2018.SingletonCoverage
