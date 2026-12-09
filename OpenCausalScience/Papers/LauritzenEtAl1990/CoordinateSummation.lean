module
public import OpenCausalScience.Papers.LauritzenEtAl1990.KernelElimination

/-! Finite coordinate reindexing for an ancestral marginal. Sums can be
reordered and split across the two sides of a conditioned moral graph.
-/

namespace OpenCausalScience.Papers.LauritzenEtAl1990.CoordinateSummation

open KernelElimination
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {A B : Type}

theorem assign_comm (x : State n A) {u v : Fin n} (a b : A) (distinct : u ≠ v) :
    assign (assign x u a) v b = assign (assign x v b) u a := by
  funext w
  by_cases atU : w = u
  · subst w
    simp [assign, distinct]
  · by_cases atV : w = v
    · subst w
      simp [assign, Ne.symm distinct]
    · simp [assign, atU, atV]

theorem sumOut_comm (states : List A) (u v : Fin n) (f : State n A → Rat) :
    sumOut states u (sumOut states v f) = sumOut states v (sumOut states u f) := by
  by_cases equal : u = v
  · subst v
    rfl
  · funext x
    simp only [sumOut]
    rw [sum_swap states states]
    apply sum_congr
    intro b _
    apply sum_congr
    intro a _
    rw [assign_comm x a b equal]

theorem marginalize_append (states : List A) (f : State n A → Rat)
    (ls rs : List (Fin n)) :
    marginalize states f (ls ++ rs) =
      marginalize states (marginalize states f ls) rs := by
  induction ls generalizing f with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.cons_append, marginalize]
    exact ih _

theorem marginalize_perm (states : List A) (f : State n A → Rat)
    {ls rs : List (Fin n)} (perm : ls.Perm rs) :
    marginalize states f ls = marginalize states f rs := by
  induction perm generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap u v rest =>
    change marginalize states (sumOut states u (sumOut states v f)) rest =
      marginalize states (sumOut states v (sumOut states u f)) rest
    rw [sumOut_comm states u v f]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem productOver_perm (f : B → Rat) {ls rs : List B} (perm : ls.Perm rs) :
    productOver ls f = productOver rs f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [productOver, List.foldr_cons] at ih ⊢; rw [ih]
  | swap u v rest =>
    change f v * (f u * productOver rest f) = f u * (f v * productOver rest f)
    rw [← Rat.mul_assoc, Rat.mul_comm (f v), Rat.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem marginalize_sumOut (states : List A) (v : Fin n) (f : State n A → Rat)
    (vertices : List (Fin n)) :
    marginalize states (sumOut states v f) vertices =
      sumOut states v (marginalize states f vertices) := by
  induction vertices generalizing f with
  | nil => rfl
  | cons w rest ih =>
    change marginalize states (sumOut states w (sumOut states v f)) rest =
      sumOut states v (marginalize states (sumOut states w f) rest)
    rw [sumOut_comm states w v f, ih]

/-- Enumerate the specified coordinates of a fixed assignment. The head
coordinate is the outermost sum. -/
def sumCoordinates (states : List A) : List (Fin n) → State n A →
    (State n A → Rat) → Rat
  | [], fixed, f => f fixed
  | v :: vs, fixed, f => sumOver states fun a => sumCoordinates states vs (assign fixed v a) f

theorem sumCoordinates_congr (states : List A) (vertices : List (Fin n))
    (fixed : State n A) (f g : State n A → Rat)
    (agree : ∀ a, (∀ v, v ∉ vertices → a v = fixed v) → f a = g a) :
    sumCoordinates states vertices fixed f = sumCoordinates states vertices fixed g := by
  induction vertices generalizing fixed with
  | nil => exact agree fixed (fun _ _ => rfl)
  | cons v vs ih =>
    simp only [sumCoordinates]
    apply sum_congr
    intro value _
    apply ih
    intro a rest
    apply agree a
    intro w absent
    have ne : w ≠ v := fun equal => absent (List.mem_cons.mpr (Or.inl equal))
    have notRest : w ∉ vs := fun mem => absent (List.mem_cons_of_mem _ mem)
    simpa only [assign, ite_eq_right ne] using rest w notRest

theorem sumCoordinates_append (states : List A) (ls rs : List (Fin n))
    (fixed : State n A) (f : State n A → Rat) :
    sumCoordinates states (ls ++ rs) fixed f =
      sumCoordinates states ls fixed (fun l => sumCoordinates states rs l f) := by
  induction ls generalizing fixed with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.cons_append, sumCoordinates]
    exact sum_congr _ _ _ fun a _ => ih _

theorem sumCoordinates_eq_marginalize (states : List A) (vertices : List (Fin n))
    (fixed : State n A) (f : State n A → Rat) :
    sumCoordinates states vertices fixed f = marginalize states f vertices fixed := by
  induction vertices generalizing fixed with
  | nil => rfl
  | cons v rest ih =>
    rw [marginalize, marginalize_sumOut]
    exact sum_congr _ _ _ fun a _ => ih _

private theorem assign_splice_left (side : Fin n → Bool) (l r : State n A)
    (v : Fin n) (a : A) (onSide : side v = true) :
    assign (splice side l r) v a = splice side (assign l v a) r := by
  funext u
  by_cases same : u = v
  · subst u
    simp [assign, splice, onSide]
  · simp [assign, splice, same]

private theorem assign_splice_right (side : Fin n → Bool) (l r : State n A)
    (v : Fin n) (a : A) (onSide : side v = false) :
    assign (splice side l r) v a = splice side l (assign r v a) := by
  funext u
  by_cases same : u = v
  · subst u
    simp [assign, splice, onSide]
  · simp [assign, splice, same]

private theorem sumCoordinates_splice_left (states : List A) (ls : List (Fin n))
    (l r : State n A) (f : State n A → Rat) (side : Fin n → Bool)
    (inLeft : ∀ v ∈ ls, side v = true) :
    sumCoordinates states ls (splice side l r) f =
      sumCoordinates states ls l (fun a => f (splice side a r)) := by
  induction ls generalizing l with
  | nil => rfl
  | cons v vs ih =>
    simp only [sumCoordinates]
    apply sum_congr
    intro a _
    rw [assign_splice_left side l r v a (inLeft v List.mem_cons_self)]
    exact ih _ (fun w mem => inLeft w (List.mem_cons_of_mem _ mem))

private theorem sumCoordinates_splice_right (states : List A) (rs : List (Fin n))
    (l r : State n A) (f : State n A → Rat) (side : Fin n → Bool)
    (inRight : ∀ v ∈ rs, side v = false) :
    sumCoordinates states rs (splice side l r) f =
      sumCoordinates states rs r (fun b => f (splice side l b)) := by
  induction rs generalizing r with
  | nil => rfl
  | cons v vs ih =>
    simp only [sumCoordinates]
    apply sum_congr
    intro b _
    rw [assign_splice_right side l r v b (inRight v List.mem_cons_self)]
    exact ih _ (fun w mem => inRight w (List.mem_cons_of_mem _ mem))

/-- Split a slice into independent coordinate enumerations on disjoint
sides. Both enumerations use the same fixed values outside their side. -/
theorem sumCoordinates_split (states : List A) (ls rs : List (Fin n))
    (fixed : State n A) (f : State n A → Rat) (side : Fin n → Bool)
    (inLeft : ∀ v ∈ ls, side v = true) (inRight : ∀ v ∈ rs, side v = false) :
    sumCoordinates states (ls ++ rs) fixed f =
      sumCoordinates states ls fixed
        (fun a => sumCoordinates states rs fixed (fun b => f (splice side a b))) := by
  have same : splice side fixed fixed = fixed := by funext v; simp [splice]
  calc
    _ = sumCoordinates states ls (splice side fixed fixed)
        (fun a => sumCoordinates states rs a f) := by
      rw [same, sumCoordinates_append]
    _ = sumCoordinates states ls fixed
        (fun a => sumCoordinates states rs (splice side a fixed) f) :=
      sumCoordinates_splice_left states ls fixed fixed _ side inLeft
    _ = _ := by
      congr 1
      funext a
      exact sumCoordinates_splice_right states rs a fixed f side inRight

theorem marginalize_mul_fixed (states : List A) (f g : State n A → Rat)
    (vertices : List (Fin n))
    (fixed : ∀ v ∈ vertices, ∀ x a, g (assign x v a) = g x) :
    marginalize states (fun x => f x * g x) vertices =
      fun x => marginalize states f vertices x * g x := by
  induction vertices generalizing f with
  | nil => rfl
  | cons v vs ih =>
    simp only [marginalize]
    have step : sumOut states v (fun x => f x * g x) = fun x => sumOut states v f x * g x := by
      funext x
      unfold sumOut
      simp only [fixed v List.mem_cons_self, sum_mul_right]
    rw [step]
    exact ih _ (fun w mem => fixed w (List.mem_cons_of_mem _ mem))

end
end OpenCausalScience.Papers.LauritzenEtAl1990.CoordinateSummation
