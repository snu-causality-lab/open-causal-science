module
public import OpenCausalScience.Papers.LauritzenEtAl1990.AncestralElimination
public import OpenCausalScience.Probability.ConditionalIndependence

/-! The finite law of a normalized local kernel product. The atoms
enumerate assignments in the same order as coordinate summation. -/

namespace OpenCausalScience.Papers.LauritzenEtAl1990.FiniteKernelLaw

open KernelElimination CoordinateSummation AncestralElimination
open Probability Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {A : Type} {G : DAG n} {states : List A}

def coordinateRows (states : List A) : List (Fin n) → State n A → List (State n A)
  | [], fixed => [fixed]
  | v :: vs, fixed => states.flatMap fun a => coordinateRows states vs (assign fixed v a)

theorem sum_coordinateRows (states : List A) (vertices : List (Fin n))
    (fixed : State n A) (f : State n A → Rat) :
    sumOver (coordinateRows states vertices fixed) f = sumCoordinates states vertices fixed f := by
  induction vertices generalizing fixed with
  | nil => simp [coordinateRows, sumCoordinates, sumOver, Rat.add_zero]
  | cons v vs ih =>
    simp only [coordinateRows, sum_flatMap, sumCoordinates]
    exact sum_congr _ _ _ fun a _ => ih (assign fixed v a)

theorem density_nonnegative (K : Kernels G states) (nonnegative : ∀ v x, 0 ≤ K.value v x)
    (vertices : List (Fin n)) (x : State n A) : 0 ≤ density K vertices x := by
  induction vertices with
  | nil =>
    change (0 : Rat) ≤ 1
    decide
  | cons v vs ih => exact Rat.mul_nonneg (nonnegative v x) ih

def kernelLaw (K : Kernels G states) (fixed : State n A)
    (nonnegative : ∀ v x, 0 ≤ K.value v x) : FiniteLaw (State n A) where
  atoms := coordinateRows states (List.finRange n) fixed
  weight := density K (List.finRange n)
  nonnegative x _ := density_nonnegative K nonnegative _ x

theorem kernel_mass_eq_marginalize (K : Kernels G states) (fixed : State n A)
    (nonnegative : ∀ v x, 0 ≤ K.value v x) (event : State n A → Bool) :
    (kernelLaw K fixed nonnegative).mass event =
      marginalize states (fun x => if event x then density K (List.finRange n) x else 0)
        (List.finRange n) fixed := by
  change sumOver (coordinateRows states (List.finRange n) fixed) _ = _
  rw [sum_coordinateRows, sumCoordinates_eq_marginalize]
  rfl

theorem kernel_mass_univ (K : Kernels G states) (fixed : State n A)
    (nonnegative : ∀ v x, 0 ≤ K.value v x) :
    (kernelLaw K fixed nonnegative).mass (fun _ => true) = 1 := by
  rw [kernel_mass_eq_marginalize]
  simp only [ite_true]
  let keep : Fin n → Bool := fun _ => false
  have all : (List.finRange n).filter (fun v => !keep v) = List.finRange n :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  have none : (List.finRange n).filter keep = [] :=
    List.filter_eq_nil_iff.mpr (by simp [keep])
  have elimination := marginalize_omitted K (List.finRange n) keep (List.nodup_finRange n)
    (by simp [keep]) (List.finRange n) (by rw [all])
  rw [elimination, none]
  rfl

end
end OpenCausalScience.Papers.LauritzenEtAl1990.FiniteKernelLaw
