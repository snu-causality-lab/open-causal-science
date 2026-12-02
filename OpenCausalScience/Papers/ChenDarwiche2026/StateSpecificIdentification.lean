module
public import Std

/-! Chen and Darwiche (UAI 2026), Proposition 6 and Appendix D.2, Figure 1(a).
https://proceedings.mlr.press/v337/chen26c.html -/

namespace OpenCausalScience.Papers.ChenDarwiche2026.StateSpecificIdentification

@[expose] public section

def sumBits (f : Bool → Rat) : Rat := f false + f true

/-- Figure 1(a), with independent latent roots A and D, treatment Y,
three job states J and a binary salary S. Each kernel takes its parents first. -/
structure Model where
  age : Bool → Rat
  degree : Bool → Rat
  years : Bool → Bool → Rat
  job : Bool → Bool → Fin 3 → Rat
  salary : Bool → Bool → Fin 3 → Bool → Rat

namespace Model

def jobMass (m : Model) (a d : Bool) (j : Fin 3) : Rat :=
  m.age a * m.degree d * m.job a d j

def observed (m : Model) (y : Bool) (j : Fin 3) (s : Bool) : Rat :=
  sumBits fun a => sumBits fun d =>
    m.jobMass a d j * m.years a y * m.salary d y j s

def intervened (m : Model) (y : Bool) (j : Fin 3) (s : Bool) : Rat :=
  sumBits fun a => sumBits fun d => m.jobMass a d j * m.salary d y j s

def observedYearsJob (m : Model) (y : Bool) (j : Fin 3) : Rat :=
  sumBits fun s => m.observed y j s

def observedJob (m : Model) (j : Fin 3) : Rat :=
  sumBits fun y => m.observedYearsJob y j

def positiveObserved (m : Model) : Prop :=
  ∀ y j s, 0 < m.observed y j s

/-- The label removes D from the salary mechanism at J = 0. -/
def salaryCSI (m : Model) : Prop :=
  ∀ d y s, m.salary d y 0 s = m.salary false y 0 s

structure Valid (m : Model) : Prop where
  ageNonnegative : ∀ a, 0 ≤ m.age a
  degreeNonnegative : ∀ d, 0 ≤ m.degree d
  yearsNonnegative : ∀ a y, 0 ≤ m.years a y
  jobNonnegative : ∀ a d j, 0 ≤ m.job a d j
  salaryNonnegative : ∀ d y j s, 0 ≤ m.salary d y j s
  ageNormalized : sumBits m.age = 1
  degreeNormalized : sumBits m.degree = 1
  yearsNormalized : ∀ a, sumBits (m.years a) = 1
  jobNormalized : ∀ a d, m.job a d 0 + m.job a d 1 + m.job a d 2 = 1
  salaryNormalized : ∀ d y j, sumBits (m.salary d y j) = 1

private theorem sum_bits_right (f : Bool → Rat) (c : Rat) :
    sumBits (fun x => f x * c) = sumBits f * c := by
  simp only [sumBits, Rat.add_mul]

private theorem sum_bits_comm (f : Bool → Bool → Rat) :
    sumBits (fun x => sumBits (f x)) = sumBits (fun y => sumBits (fun x => f x y)) := by
  simp only [sumBits]
  grind

private theorem observed_years_job_factorization (m : Model) (valid : m.Valid)
    (y : Bool) (j : Fin 3) :
    m.observedYearsJob y j = sumBits (fun a => sumBits (fun d =>
      m.jobMass a d j * m.years a y)) := by
  unfold observedYearsJob observed
  rw [sum_bits_comm]
  congr 1
  funext a
  rw [sum_bits_comm]
  congr 1
  funext d
  simp only [sumBits, ← Rat.mul_add]
  rw [show m.salary d y j false + m.salary d y j true = 1 from valid.salaryNormalized d y j,
    Rat.mul_one]

private theorem observed_job_factorization (m : Model) (valid : m.Valid) (j : Fin 3) :
    m.observedJob j = sumBits (fun a => sumBits (fun d => m.jobMass a d j)) := by
  unfold observedJob
  simp only [observed_years_job_factorization m valid]
  rw [sum_bits_comm]
  congr 1
  funext a
  rw [sum_bits_comm]
  congr 1
  funext d
  simp only [sumBits, ← Rat.mul_add]
  rw [show m.years a false + m.years a true = 1 from valid.yearsNormalized a, Rat.mul_one]

/-- The state effect at J = 0 is an observational functional for every
compatible rational CPT model with a supported (Y, J = 0) cell. -/
theorem state_recovery (m : Model) (valid : m.Valid) (csi : m.salaryCSI)
    (y s : Bool) (supported : m.observedYearsJob y 0 ≠ 0) :
    m.intervened y 0 s = m.observedJob 0 * (m.observed y 0 s / m.observedYearsJob y 0) := by
  have obs : m.observed y 0 s = m.observedYearsJob y 0 * m.salary false y 0 s := by
    unfold observed
    rw [observed_years_job_factorization m valid]
    simp only [csi _ y s, sum_bits_right]
  have int : m.intervened y 0 s = m.observedJob 0 * m.salary false y 0 s := by
    unfold intervened
    rw [observed_job_factorization m valid]
    simp only [csi _ y s, sum_bits_right]
  rw [int, obs, Rat.mul_comm (m.observedYearsJob y 0) _, Rat.mul_div_cancel supported]

def Compatible (m : Model) : Prop := m.Valid ∧ m.positiveObserved ∧ m.salaryCSI

def SameObserved (left right : Model) : Prop :=
  ∀ y j s, left.observed y j s = right.observed y j s

def StateIdentifiable (y : Bool) (j : Fin 3) (s : Bool) : Prop :=
  ∀ left right : Model, left.Compatible → right.Compatible →
    left.SameObserved right → left.intervened y j s = right.intervened y j s

def VariableIdentifiable : Prop :=
  ∀ y j s, StateIdentifiable y j s

theorem entry_level_identifiable (y s : Bool) : StateIdentifiable y 0 s := by
  intro left right hl hr same
  have supported (m : Model) (positive : m.positiveObserved) :
      m.observedYearsJob y 0 ≠ 0 := by
    have hfalse := positive y 0 false
    have htrue := positive y 0 true
    simp only [observedYearsJob, sumBits]
    grind
  have sameYearsJob (years : Bool) :
      left.observedYearsJob years 0 = right.observedYearsJob years 0 := by
    simp only [observedYearsJob, sumBits, same years 0]
  have sameJob : left.observedJob 0 = right.observedJob 0 := by
    simp only [observedJob, sumBits, sameYearsJob]
  rw [state_recovery left hl.1 hl.2.2 y s (supported left hl.2.1),
    state_recovery right hr.1 hr.2.2 y s (supported right hr.2.1), sameJob, sameYearsJob, same]

end Model

/-- The two parameterizations in Appendix D.2. Set first to true for Θ₁. -/
def witness (first : Bool) : Model where
  age := fun _ => 1 / 2
  degree := fun _ => 1 / 2
  years := fun a y => if a = y then 1 else 0
  job := fun a d j => if j = 0 then 1 / 100 else
    if (a ^^ d) = decide (j = 2) then 99 / 100 else 0
  salary := fun d y j s => if j = 0 then 1 / 2 else
    if (if first then (decide (j = 2) ^^ d ^^ y) else false) = s
    then 99 / 100 else 1 / 100

private theorem job_states (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  omega

theorem witness_compatible (first : Bool) : (witness first).Compatible := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro a
      change 0 ≤ (1 / 2 : Rat)
      decide +kernel
    · intro d
      change 0 ≤ (1 / 2 : Rat)
      decide +kernel
    · intro a y
      cases first <;> cases a <;> cases y <;> decide +kernel
    · intro a d j
      rcases job_states j with rfl | rfl | rfl <;>
        cases first <;> cases a <;> cases d <;> decide +kernel
    · intro d y j s
      rcases job_states j with rfl | rfl | rfl <;>
        cases first <;> cases d <;> cases y <;> cases s <;> decide +kernel
    · cases first <;> decide +kernel
    · cases first <;> decide +kernel
    · intro a
      cases first <;> cases a <;> decide +kernel
    · intro a d
      cases first <;> cases a <;> cases d <;> decide +kernel
    · intro d y j
      rcases job_states j with rfl | rfl | rfl <;>
        cases first <;> cases d <;> cases y <;> decide +kernel
  · intro y j s
    rcases job_states j with rfl | rfl | rfl <;>
      cases first <;> cases y <;> cases s <;> decide +kernel
  · intro d y s
    rfl

theorem witnesses_same_observed : (witness true).SameObserved (witness false) := by
  intro y j s
  rcases job_states j with rfl | rfl | rfl <;> cases y <;> cases s <;> decide +kernel

theorem witness_interventional_cells :
    (witness true).intervened false 1 true = 99 / 400 ∧
      (witness false).intervened false 1 true = 99 / 20000 := by
  decide +kernel

theorem witnesses_differ_under_intervention :
    (witness true).intervened false 1 true ≠ (witness false).intervened false 1 true := by
  decide +kernel

/-- Proposition 6 on Figure 1(a) with the state spaces in Appendix D.2. -/
theorem state_identifiable_variable_not_identifiable :
    Model.StateIdentifiable false 0 false ∧ ¬ Model.VariableIdentifiable := by
  refine ⟨Model.entry_level_identifiable false false, ?_⟩
  intro all
  exact witnesses_differ_under_intervention
    (all false 1 true (witness true) (witness false)
      (witness_compatible true) (witness_compatible false) witnesses_same_observed)

end
end OpenCausalScience.Papers.ChenDarwiche2026.StateSpecificIdentification
