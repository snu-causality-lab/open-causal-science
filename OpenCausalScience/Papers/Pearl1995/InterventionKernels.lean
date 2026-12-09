module
public import OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
public import OpenCausalScience.Papers.LauritzenEtAl1990.FiniteKernelLaw

/-! Atomic interventions on finite local kernels. The intervened
variables have point-mass kernels on the DAG with incoming arrows
removed. Events on untouched ancestral coordinates keep their mass. -/

namespace OpenCausalScience.Papers.Pearl1995.InterventionKernels

open HauserBuhlmann2012.InterventionalEquivalence (cutIncoming cut_edge_iff)
open LauritzenEtAl1990.KernelElimination
open LauritzenEtAl1990.CoordinateSummation
open LauritzenEtAl1990.AncestralElimination
open LauritzenEtAl1990.FiniteKernelLaw
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {A : Type} [DecidableEq A] {G : DAG n} {states : List A}

/-- Replace the targeted local factors with supported point masses. -/
def interventionKernels (K : Kernels G states) (target : Fin n → Bool)
    (setting : State n A) (unique : states.Nodup)
    (support : ∀ v, target v = true → setting v ∈ states) :
    Kernels (cutIncoming G target) states where
  value v x := if target v then (if x v = setting v then 1 else 0) else K.value v x
  readsFamily := by
    intro v x y agree
    cases action : target v
    · simp only [Bool.false_eq_true, ite_false]
      apply K.readsFamily
      intro u either
      rcases either with equal | edge
      · exact agree u (.inl equal)
      · exact agree u (.inr (cut_edge_iff.mpr ⟨edge, action⟩))
    · have same := agree v (.inl rfl)
      simp [same]
  normalized := by
    intro v x
    cases onTarget : target v
    · simpa only [onTarget, Bool.false_eq_true, ite_false] using K.normalized v x
    · simpa only [onTarget, ite_true, assign, ite_eq_left rfl, support v onTarget] using
        sum_point states (setting v) 1 unique

theorem intervention_nonnegative (K : Kernels G states) (target : Fin n → Bool)
    (setting : State n A) (unique : states.Nodup)
    (support : ∀ v, target v = true → setting v ∈ states)
    (nonnegative : ∀ v x, 0 ≤ K.value v x) (v : Fin n) (x : State n A) :
    0 ≤ (interventionKernels K target setting unique support).value v x := by
  change 0 ≤ if target v then (if x v = setting v then 1 else 0) else K.value v x
  split
  · split
    · decide
    · decide
  · exact nonnegative v x

theorem intervention_density_untargeted (K : Kernels G states) (target : Fin n → Bool)
    (setting : State n A) (unique : states.Nodup)
    (support : ∀ v, target v = true → setting v ∈ states)
    (vertices : List (Fin n)) (untouched : ∀ v ∈ vertices, target v = false)
    (x : State n A) :
    density (interventionKernels K target setting unique support) vertices x =
      density K vertices x := by
  apply product_congr
  intro v member
  simp [interventionKernels, untouched v member]

omit [DecidableEq A] in
private theorem mass_of_ancestral_event (K : Kernels G states) (fixed : State n A)
    (nonnegative : ∀ v x, 0 ≤ K.value v x)
    (keep : Fin n → Bool) (event : State n A → Bool)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (reads : ∀ x y, (∀ v, keep v = true → x v = y v) → event x = event y) :
    (kernelLaw K fixed nonnegative).mass event =
      marginalize states
        (fun x => if event x then density K ((List.finRange n).filter keep) x else 0)
        ((List.finRange n).filter keep) fixed := by
  let all := List.finRange n
  let kept := all.filter keep
  let removed := all.filter fun v => !keep v
  let indicator : State n A → Rat := fun x => if event x then 1 else 0
  have partition : (removed ++ kept).Perm all := by
    simpa only [Bool.not_not] using List.filter_append_perm (fun v => !keep v) all
  have unaltered : ∀ v ∈ removed, ∀ x a, indicator (assign x v a) = indicator x := by
    intro v member x a
    have omitted := (List.mem_filter.mp member).2
    have sameEvent : event (assign x v a) = event x := by
      apply reads
      intro u included
      have distinct : u ≠ v := by
        intro equal
        subst u
        simp [included] at omitted
      simp [assign, distinct]
    simp only [indicator, sameEvent]
  have mulIndicator (f : State n A → Rat) :
      (fun x => if event x then f x else 0) = fun x => f x * indicator x := by
    funext x
    cases h : event x <;> simp [indicator, h, Rat.mul_zero, Rat.mul_one]
  rw [kernel_mass_eq_marginalize, mulIndicator, mulIndicator,
    marginalize_perm states _ partition.symm, marginalize_append,
    marginalize_mul_fixed states _ indicator removed unaltered,
    marginalize_omitted K all keep (List.nodup_finRange n) ancestral removed (List.Perm.refl _)]

/-- A point intervention has no effect on a readout of an untouched
ancestral set. Domain and pretreatment covariates can be read together. -/
theorem intervention_ancestral_event_mass (K : Kernels G states) (target : Fin n → Bool)
    (setting fixed : State n A) (unique : states.Nodup)
    (support : ∀ v, target v = true → setting v ∈ states)
    (nonnegative : ∀ v x, 0 ≤ K.value v x)
    (keep : Fin n → Bool) (event : State n A → Bool)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (untouched : ∀ v, keep v = true → target v = false)
    (reads : ∀ x y, (∀ v, keep v = true → x v = y v) → event x = event y) :
    (kernelLaw (interventionKernels K target setting unique support) fixed
      (intervention_nonnegative K target setting unique support nonnegative)).mass event =
        (kernelLaw K fixed nonnegative).mass event := by
  rw [mass_of_ancestral_event _ _ _ keep event
    (fun _ _ edge inside => ancestral _ _ (cut_edge_iff.mp edge).1 inside) reads,
    mass_of_ancestral_event K fixed nonnegative keep event ancestral reads]
  have retained := intervention_density_untargeted K target setting unique support
    ((List.finRange n).filter keep) (fun v member => untouched v (List.mem_filter.mp member).2)
  simp only [retained]

end
end OpenCausalScience.Papers.Pearl1995.InterventionKernels
