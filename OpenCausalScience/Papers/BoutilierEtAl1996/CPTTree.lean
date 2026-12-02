module
public import Std

/-! Boutilier et al. (UAI 1996), §3.1, Theorem 3.2 and the construction of
the reduced CPT-tree. Leaves can store entire conditional probability rows. -/

namespace OpenCausalScience.Papers.BoutilierEtAl1996.CPTTree

@[expose] public section

variable {V D : Type} {State : V → Type}

inductive Tree (V : Type) (State : V → Type) (D : Type) where
  | leaf (row : D)
  | test (v : V) (branches : State v → Tree V State D)

def Tree.eval (values : ∀ v, State v) : Tree V State D → D
  | .leaf row => row
  | .test v branches => (branches (values v)).eval values

def Tree.restrict (context : ∀ v, Option (State v)) : Tree V State D → Tree V State D
  | .leaf row => .leaf row
  | .test v branches =>
    match context v with
    | some value => (branches value).restrict context
    | none => .test v fun value => (branches value).restrict context

def Tree.readsAlong (values : ∀ v, State v) (parent : V) : Tree V State D → Prop
  | .leaf _ => False
  | .test v branches => v = parent ∨ (branches (values v)).readsAlong values parent

def Consistent (context : ∀ v, Option (State v)) (values : ∀ v, State v) : Prop :=
  ∀ v value, context v = some value → values v = value

theorem Tree.eval_restrict (tree : Tree V State D) (context : ∀ v, Option (State v))
    (values : ∀ v, State v) (agrees : Consistent context values) :
    (tree.restrict context).eval values = tree.eval values := by
  induction tree with
  | leaf => rfl
  | test v branches ih =>
    cases fixed : context v with
    | none => simpa only [Tree.restrict, fixed, Tree.eval] using ih (values v)
    | some value => simpa only [Tree.restrict, fixed, Tree.eval, agrees v value fixed] using ih value

theorem Tree.reads_along_restrict_iff (tree : Tree V State D)
    (context : ∀ v, Option (State v)) (values : ∀ v, State v) (parent : V)
    (agrees : Consistent context values) (free : context parent = none) :
    (tree.restrict context).readsAlong values parent ↔ tree.readsAlong values parent := by
  induction tree with
  | leaf => rfl
  | test v branches ih =>
    cases fixed : context v with
    | none => simp only [Tree.restrict, fixed, Tree.readsAlong, ih (values v)]
    | some value =>
      have distinct : v ≠ parent := by
        intro eq
        subst v
        rw [free] at fixed
        contradiction
      simpa only [Tree.restrict, fixed, Tree.readsAlong, agrees v value fixed, distinct,
        false_or] using ih value

private theorem Tree.eval_eq_of_same_reads (tree : Tree V State D)
    (first second : ∀ v, State v) (parent : V)
    (agreeAway : ∀ v, v ≠ parent → first v = second v)
    (unread : ¬ tree.readsAlong first parent) :
    tree.eval first = tree.eval second := by
  induction tree with
  | leaf => rfl
  | test v branches ih =>
    have different : v ≠ parent := fun eq => unread (.inl eq)
    have tail_unread : ¬ (branches (first v)).readsAlong first parent :=
      fun reads => unread (.inr reads)
    simp only [Tree.eval, ← agreeAway v different]
    exact ih (first v) tail_unread

/-- If no consistent assignment follows a path testing the parent, changing
only that parent leaves the conditional row unchanged within the context. -/
theorem Tree.vacuous_of_no_consistent_path (tree : Tree V State D)
    (context : ∀ v, Option (State v)) (parent : V)
    (noPath : ∀ values, Consistent context values → ¬ tree.readsAlong values parent)
    (first second : ∀ v, State v) (agrees : Consistent context first)
    (agreeAway : ∀ v, v ≠ parent → first v = second v) :
    tree.eval first = tree.eval second :=
  tree.eval_eq_of_same_reads first second parent agreeAway (noPath first agrees)

end
end OpenCausalScience.Papers.BoutilierEtAl1996.CPTTree
