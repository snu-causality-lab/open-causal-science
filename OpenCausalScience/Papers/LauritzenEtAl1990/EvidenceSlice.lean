module
public import OpenCausalScience.Papers.LauritzenEtAl1990.FiniteKernelLaw

/-! Conditioning on fixed coordinates leaves a sum over the free coordinates. -/

namespace OpenCausalScience.Papers.LauritzenEtAl1990.EvidenceSlice

open KernelElimination CoordinateSummation FiniteKernelLaw
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {A : Type} {G : DAG n} {states : List A}

def agreesOn [DecidableEq A] (coords : List (Fin n)) (w x : State n A) : Bool :=
  coords.all fun v => decide (x v = w v)

theorem agreesOn_eq_true [DecidableEq A] {coords : List (Fin n)} {w x : State n A} :
    agreesOn coords w x = true ↔ ∀ v ∈ coords, x v = w v := by
  simp [agreesOn, List.all_eq_true]

def overwrite (coords : List (Fin n)) (w fixed : State n A) : State n A :=
  fun v => if v ∈ coords then w v else fixed v

private theorem sum_zero {B : Type} (values : List B) : sumOver values (fun _ => 0) = 0 := by
  induction values with
  | nil => rfl
  | cons a rest ih =>
    change 0 + sumOver rest (fun _ => 0) = 0
    rw [ih, Rat.zero_add]

private theorem coordinate_zero (states : List A) (coords : List (Fin n)) (x : State n A) :
    sumCoordinates states coords x (fun _ => 0) = 0 := by
  induction coords generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [sumCoordinates, ih, sum_zero]

private theorem sumCoordinates_fixed_congr (states : List A) (coords : List (Fin n))
    (x y : State n A) (f : State n A → Rat)
    (agree : ∀ v, v ∉ coords → x v = y v) :
    sumCoordinates states coords x f = sumCoordinates states coords y f := by
  induction coords generalizing x y with
  | nil =>
    simp only [sumCoordinates]
    exact congrArg f (funext fun v => agree v (by simp))
  | cons v vs ih =>
    simp only [sumCoordinates]
    apply sum_congr
    intro a _
    apply ih
    intro u outside
    by_cases same : u = v
    · subst u
      simp [assign]
    · simp [assign, same, agree u (by simp [same, outside])]

theorem sumCoordinates_slice [DecidableEq A]
    (states : List A) (coords : List (Fin n)) (w x : State n A) (f : State n A → Rat)
    (unique : states.Nodup) (distinct : coords.Nodup) (support : ∀ v ∈ coords, w v ∈ states) :
    sumCoordinates states coords x (fun a => if agreesOn coords w a then f a else 0) =
      f (overwrite coords w x) := by
  induction coords generalizing x with
  | nil =>
    have same : overwrite [] w x = x := by funext v; simp [overwrite]
    simp [sumCoordinates, agreesOn, same]
  | cons v vs ih =>
    obtain ⟨absent, tailDistinct⟩ := List.nodup_cons.mp distinct
    have remaining (a : A) :
        sumCoordinates states vs (assign x v a)
          (fun b => if agreesOn (v :: vs) w b then f b else 0) =
        if a = w v then f (overwrite (v :: vs) w x) else 0 := by
      have restricted :
          sumCoordinates states vs (assign x v a)
            (fun b => if agreesOn (v :: vs) w b then f b else 0) =
          sumCoordinates states vs (assign x v a)
            (fun b => if a = w v then if agreesOn vs w b then f b else 0 else 0) := by
        apply sumCoordinates_congr
        intro b agree
        have h : b v = a := by simpa [assign] using agree v absent
        by_cases same : a = w v <;> simp [agreesOn, h, same]
      rw [restricted]
      by_cases same : a = w v
      · subst a
        simp only [ite_true]
        rw [ih (assign x v (w v)) tailDistinct (fun u hu => support u (List.mem_cons_of_mem _ hu))]
        apply congrArg f
        funext u
        by_cases same : u = v
        · subst u
          simp [overwrite, assign, absent]
        · simp [overwrite, assign, same]
      · simp [same, coordinate_zero]
    simp only [sumCoordinates]
    calc
      _ = sumOver states (fun a => if a = w v then f (overwrite (v :: vs) w x) else 0) :=
        sum_congr states _ _ (fun a _ => remaining a)
      _ = _ := by rw [sum_point states _ _ unique, ite_eq_left (support v List.mem_cons_self)]

theorem kernel_mass_eq_slice [DecidableEq A]
    (K : Kernels G states) (fixed w : State n A) (nonnegative : ∀ v x, 0 ≤ K.value v x)
    (condition : Fin n → Bool) (event : State n A → Bool)
    (unique : states.Nodup) (support : ∀ v, condition v = true → w v ∈ states) :
    (kernelLaw K fixed nonnegative).mass
        (fun x => agreesOn ((List.finRange n).filter condition) w x && event x) =
      sumCoordinates states ((List.finRange n).filter fun v => !condition v) w
        (fun x => if event x then density K (List.finRange n) x else 0) := by
  let given := (List.finRange n).filter condition
  let free := (List.finRange n).filter fun v => !condition v
  let f := fun x => if event x then density K (List.finRange n) x else 0
  let masked := fun x => if agreesOn given w x && event x then density K (List.finRange n) x else 0
  have rest (a : State n A) :
      sumCoordinates states free a masked =
        if agreesOn given w a then sumCoordinates states free a f else 0 := by
    have normalized : sumCoordinates states free a masked =
        sumCoordinates states free a (fun b => if agreesOn given w a then f b else 0) := by
      apply sumCoordinates_congr
      intro b agree
      have fixedEvidence : agreesOn given w b = agreesOn given w a := by
        apply Bool.eq_iff_iff.mpr
        simp only [agreesOn_eq_true]
        have same (v : Fin n) (hv : v ∈ given) : b v = a v :=
          agree v (by simp [free, (List.mem_filter.mp hv).2])
        constructor
        · intro agreeW v hv
          exact (same v hv).symm.trans (agreeW v hv)
        · intro agreeW v hv
          exact (same v hv).trans (agreeW v hv)
      cases h : agreesOn given w a <;> simp [masked, f, fixedEvidence, h]
    rw [normalized]
    cases agreesOn given w a <;> simp [coordinate_zero]
  rw [kernel_mass_eq_marginalize]
  change marginalize states masked (List.finRange n) fixed = _
  calc
    _ = sumCoordinates states (given ++ free) fixed masked := by
      rw [sumCoordinates_eq_marginalize, marginalize_perm states _ (List.filter_append_perm condition _)]
    _ = sumCoordinates states given fixed
        (fun a => if agreesOn given w a then sumCoordinates states free a f else 0) := by
      rw [sumCoordinates_append]
      exact sumCoordinates_congr states given fixed _ _ (fun a _ => rest a)
    _ = sumCoordinates states free (overwrite given w fixed) f :=
      sumCoordinates_slice states given w fixed _ unique
        ((List.nodup_finRange n).filter condition) (fun v hv => support v (List.mem_filter.mp hv).2)
    _ = _ := by
      apply sumCoordinates_fixed_congr
      intro v outside
      have mem : condition v = true := by
        cases h : condition v
        · exact (outside (by simp [free, h])).elim
        · rfl
      simp [overwrite, given, mem]

end

end OpenCausalScience.Papers.LauritzenEtAl1990.EvidenceSlice
