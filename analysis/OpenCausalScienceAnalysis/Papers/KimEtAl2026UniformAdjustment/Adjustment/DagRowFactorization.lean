import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.WorldTerms
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
Pointwise compatibility with each local equation and factorization of the
exact weighted mass of a full row under independent finite site noises.
The local mechanism can be instantiated with the tuple-routing model.
-/

namespace NPAdjustment.FullDagRouting

open CtfLean.WorldTerms
open scoped Classical BigOperators

variable {X : Type} {V U : X → Type} {g : Graph X}

abbrev LocalStep (g : Graph X) (V U : X → Type) :=
  (x : X) → U x → ((p : X) → g.parent p x → V p) → V x

def localStepModel (step : LocalStep g V U) : Model V ((x : X) → U x) g where
  mechanism x state := step x (state x)

/-- At a fixed full row, use its parent values and override the local update
only when the intervention clamps this node. -/
def stepAtRow (step : LocalStep g V U) (hard : HardIntervention V) (row : Valuation V)
    (x : X) (localNoise : U x) : V x :=
  match hard x with
  | some v => v
  | none => step x localNoise (fun p _ => row p)

theorem matches_row_iff_local (step : LocalStep g V U) (state : (x : X) → U x)
    (hard : HardIntervention V) (row : Valuation V) :
    runHard (localStepModel step) state hard = row ↔
      ∀ x, stepAtRow step hard row x (state x) = row x := by
  constructor
  · intro he x
    rw [← he]
    have h := runHard.eq_def (localStepModel step) state hard x
    cases hs : hard x <;> simpa only [stepAtRow, hs, localStepModel] using h.symm
  · intro he
    funext x
    refine (InvImage.wf g.rank Nat.lt_wfRel.wf).induction
      (C := fun y => runHard (localStepModel step) state hard y = row y) x ?_
    intro y ih
    have candidate := he y
    rw [runHard.eq_def (localStepModel step) state hard y]
    cases hs : hard y with
    | some v =>
        simpa only [hs, stepAtRow] using candidate
    | none =>
        change step y (state y) (fun p _ => runHard (localStepModel step) state hard p) = row y
        have hp : (fun p (h : g.parent p y) => runHard (localStepModel step) state hard p) =
            fun p _ => row p := by
          funext p h
          exact ih p (g.parentBefore h)
        rw [hp]
        simpa only [stepAtRow, hs] using candidate

variable {W : Type} [CommSemiring W]

noncomputable def localRowWeight [∀ x, Fintype (U x)]
    (step : LocalStep g V U) (mass : (x : X) → U x → W)
    (hard : HardIntervention V) (row : Valuation V) (x : X) : W :=
  ∑ n : U x, if stepAtRow step hard row x n = row x then mass x n else 0

/-- For finite independent noise coordinates, the probability of a full row
is the product of its local row probabilities, for any hard intervention. -/
theorem independent_noise_factorizes [Fintype X] [DecidableEq X] [∀ x, Fintype (U x)]
    (step : LocalStep g V U) (mass : (x : X) → U x → W)
    (hard : HardIntervention V) (row : Valuation V) :
    (∑ noise : (x : X) → U x,
      if runHard (localStepModel step) noise hard = row then ∏ x, mass x (noise x) else 0) =
      ∏ x, localRowWeight step mass hard row x := by
  calc
    _ = ∑ noise : (x : X) → U x,
        ∏ x, if stepAtRow step hard row x (noise x) = row x then mass x (noise x) else 0 := by
      apply Finset.sum_congr rfl
      intro noise _
      rw [Fintype.prod_ite_zero]
      simp only [matches_row_iff_local]
    _ = _ := (Fintype.prod_sum (fun x n =>
      if stepAtRow step hard row x n = row x then mass x n else 0)).symm

/-- Finite local noise weights sum to the total CPT row weight. -/
theorem local_transition_total {x : X} [Fintype (V x)] [Fintype (U x)]
    (update : U x → V x) (mass : U x → W) :
    (∑ y : V x, ∑ n : U x, if update n = y then mass n else 0) = ∑ n, mass n := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp

/-- A finite stochastic table can be sampled by one random response function.
The function's row coordinates are independent before the parent row is chosen. -/
theorem response_table_matches_cpt {R A : Type} [Fintype R] [DecidableEq R] [Fintype A]
    (cpt : R → A → W) (normalized : ∀ r, ∑ a, cpt r a = 1)
    (active : R) (value : A) :
    (∑ table : R → A, if table active = value then ∏ r, cpt r (table r) else 0) =
      cpt active value := by
  let restricted : R → A → W := fun r a =>
    if r = active → a = value then cpt r a else 0
  calc
    _ = ∑ table : R → A, ∏ r, restricted r (table r) := by
      apply Finset.sum_congr rfl
      intro table _
      unfold restricted
      rw [Fintype.prod_ite_zero]
      have prop : (∀ r, r = active → table r = value) ↔ table active = value := by
        constructor
        · intro h
          exact h active rfl
        · intro hv r hr
          rwa [hr]
      simp only [prop]
    _ = ∏ r, ∑ a, restricted r a := (Fintype.prod_sum restricted).symm
    _ = _ := by
      rw [Finset.prod_eq_single active]
      · simp [restricted]
      · intro r _ h
        simpa [restricted, h] using normalized r
      · intro h
        exact (h (Finset.mem_univ active)).elim

#print axioms matches_row_iff_local
#print axioms independent_noise_factorizes
#print axioms local_transition_total
#print axioms response_table_matches_cpt

end NPAdjustment.FullDagRouting
