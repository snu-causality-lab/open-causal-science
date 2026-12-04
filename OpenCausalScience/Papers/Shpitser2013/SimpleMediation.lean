module
public import OpenCausalScience.Papers.ShpitserTchetgenTchetgen2016.EdgeGFormula
public import OpenCausalScience.Probability.FiniteSummation

/-! The path-specific response on A → M → Y and A → Y when the first
path receives the active treatment and the second receives the baseline.
This finite fully observed case uses the edge g-formula. -/

namespace OpenCausalScience.Papers.Shpitser2013.SimpleMediation

open ShpitserTchetgenTchetgen2016.EdgeGFormula
open Probability.FiniteSummation

@[expose] public section

def graph : DAG 3 where
  edge u v := decide (u.val < v.val)
  rank u := u.val
  edge_increases := by simp

def cell (a mediator y : Bool) : Assignment 3 :=
  fun v => if v = 0 then a else if v = 1 then mediator else y

def settings (active baseline : Bool) : EdgeSetting 3 :=
  fun u v => if u = 0 ∧ v = 1 then some active else
    if u = 0 ∧ v = 2 then some baseline else none

private theorem parent_zero (edges : EdgeSetting 3) (row : Assignment 3) :
    parents graph edges row 0 = cell false false false := by
  funext v
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private theorem parent_one (active baseline a mediator y : Bool) :
    parents graph (settings active baseline) (cell a mediator y) 1 =
      cell active false false := by
  funext v
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private theorem parent_two (active baseline a mediator y : Bool) :
    parents graph (settings active baseline) (cell a mediator y) 2 =
      cell baseline mediator false := by
  funext v
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private theorem root_mass_sum {Ω : Type} (m : Model 3 Ω) (unit : Fin 3 → Ω)
    (shape : m.graph = graph)
    (support : observedParentMass m unit 0 (cell false false false) ≠ 0) :
    observedConditional m unit 0 (cell false false false) false +
      observedConditional m unit 0 (cell false false false) true = 1 := by
  rw [observed_conditional_eq_local_mass _ _ _ _ _ support,
    observed_conditional_eq_local_mass _ _ _ _ _ support, shape,
    parent_zero, localMass, localMass]
  change sumOver (m.atoms 0) (fun a =>
      m.weight 0 a * indicator (m.mechanism 0 a (cell false false false) == false)) +
    sumOver (m.atoms 0) (fun a =>
      m.weight 0 a * indicator (m.mechanism 0 a (cell false false false) == true)) = 1
  rw [← sum_add]
  calc
    _ = sumOver (m.atoms 0) (m.weight 0) := by
      apply sum_congr
      intro a _
      cases m.mechanism 0 a (cell false false false) <;>
        simp [indicator, Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero]
    _ = 1 := m.normalized 0

/-- Summing the edge-intervened joint response over natural treatment
and mediator values gives the mediation formula for the selected path. -/
theorem identified_path_mass {Ω : Type} (m : Model 3 Ω) (unit : Fin 3 → Ω)
    (shape : m.graph = graph) (active baseline y : Bool)
    (supportA : observedParentMass m unit 0 (cell false false false) ≠ 0)
    (supportM : observedParentMass m unit 1 (cell active false false) ≠ 0)
    (supportY : ∀ mediator, observedParentMass m unit 2 (cell baseline mediator false) ≠ 0) :
    sumOver [false, true] (fun mediator =>
      sumOver [false, true] (fun a =>
        jointMass m unit (settings active baseline) (cell a mediator y))) =
    sumOver [false, true] (fun mediator =>
      observedConditional m unit 1 (cell active false false) mediator *
        observedConditional m unit 2 (cell baseline mediator false) y) := by
  apply sum_congr
  intro mediator _
  have row_mass (a : Bool) : jointMass m unit (settings active baseline) (cell a mediator y) =
      observedConditional m unit 0 (cell false false false) a *
        (observedConditional m unit 1 (cell active false false) mediator *
          observedConditional m unit 2 (cell baseline mediator false) y) := by
    rw [edge_g_formula]
    · have vertices : List.finRange 3 = [0, 1, 2] := by decide +kernel
      rw [vertices]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Rat.mul_one, shape,
        parent_zero, parent_one, parent_two]
      rfl
    · intro v
      rw [shape]
      have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases h with rfl | rfl | rfl
      · rw [parent_zero]
        exact supportA
      · rw [parent_one]
        exact supportM
      · rw [parent_two]
        exact supportY mediator
  rw [sum_congr _ _ _ (fun a _ => row_mass a), sum_mul_right]
  change (observedConditional m unit 0 (cell false false false) false +
    (observedConditional m unit 0 (cell false false false) true + 0)) * _ = _
  rw [Rat.add_zero, root_mass_sum m unit shape supportA, Rat.one_mul]

end
end OpenCausalScience.Papers.Shpitser2013.SimpleMediation
