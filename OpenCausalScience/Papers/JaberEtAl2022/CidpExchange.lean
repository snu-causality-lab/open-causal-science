module
public import OpenCausalScience.Papers.ShpitserPearl2006Conditional.ExchangeAndNormalize

/-! # Rule 2 exchanges and normalization in CIDP

Jaber, Ribeiro, Zhang and Bareinboim, R-86 (May 2022), Theorem 1 Rule 2 and
Algorithm 2. Line 5 moves an action into the observations and line 9 moves
an observation into the actions. Line 11 divides the identified joint by its
sum over the outcome. The probability statement behind both exchanges is
Pearl's Rule 2 in each causal diagram of the equivalence class.

The finite structural model below has binary vertices over a DAG, a finite
exogenous distribution shared by all mechanisms, and mechanisms that see only the
values of their parents. Latent vertices are allowed.
For an exchanged vertex `z` with the other interventions fixed, the natural
value of `z` and the responses after setting `z` form the response model of
`Pearl1995.RuleTwo`. Its natural regime agrees with the structural model
because setting a vertex to its natural value changes no value.

`rule_two_exchange` gives the supported exchange in either direction.
`exchanges_then_normalize` composes a line 5 exchange, a line 9 exchange and
the normalization of line 11, as in Example 4. The cellwise independences
are premises. Theorem 1 obtains the exchanges from m-separation in the
manipulated PAG, and that graphical step is not formalized here. The
identified joint of line 10 is also a premise.
Sources:
https://causalai.net/r86.pdf#page=5
https://causalai.net/r86.pdf#page=8
-/

namespace OpenCausalScience.Papers.JaberEtAl2022.CidpExchange

open TianPearl2003.AncestralMarginal (evaluate Setting)
open Pearl1995.RuleTwo (Model)
open ShpitserPearl2006Conditional.ExchangeAndNormalize

@[expose] public section

/-- A finite binary structural model over a DAG that may contain latent vertices. -/
structure SCM (n : Nat) (Ω : Type) where
  graph : DAG n
  mechanism : Ω → Fin n → (Fin n → Bool) → Bool
  atoms : List Ω
  weight : Ω → Rat
  nonnegative : ∀ atom ∈ atoms, 0 ≤ weight atom
  normalized : (atoms.map weight).sum = 1

variable {n : Nat} {Ω Y W : Type}

/-- Add the intervention `z = value` to the interventions `fixed`. -/
def setAt (fixed : Setting n) (z : Fin n) (value : Bool) : Setting n :=
  fun v => if v = z then some value else fixed v

namespace SCM

variable (M : SCM n Ω)

def values (fixed : Setting n) (unit : Ω) : Fin n → Bool :=
  evaluate M.graph M.mechanism unit fixed

/-- The mass of an event of the vertex values under the interventions `fixed`. -/
def regimeMass (fixed : Setting n) (event : (Fin n → Bool) → Bool) : Rat :=
  Probability.FiniteMass.mass M.atoms M.weight fun unit => event (M.values fixed unit)

theorem regimeMass_congr (fixed : Setting n) {first second : (Fin n → Bool) → Bool}
    (same : ∀ v, first v = second v) : M.regimeMass fixed first = M.regimeMass fixed second := by
  unfold regimeMass
  rw [funext same]

private theorem values_of_fixed (fixed : Setting n) (unit : Ω) (v : Fin n) (x : Bool)
    (assigned : fixed v = some x) : M.values fixed unit v = x := by
  unfold values
  rw [evaluate, assigned]

private theorem values_of_free (fixed : Setting n) (unit : Ω) (v : Fin n)
    (free : fixed v = none) : M.values fixed unit v =
      M.mechanism unit v (fun u => if _ : M.graph.edge u v = true then M.values fixed unit u
        else false) := by
  unfold values
  rw [evaluate, free]

/-- Setting a free vertex to its natural value leaves every value unchanged. -/
theorem values_set_natural (fixed : Setting n) (z : Fin n) (free : fixed z = none) (unit : Ω) :
    M.values (setAt fixed z (M.values fixed unit z)) unit = M.values fixed unit := by
  funext v
  induction bound : M.graph.rank v using Nat.strongRecOn generalizing v with
  | ind rank ih =>
    by_cases same : v = z
    · subst same
      rw [values_of_fixed M _ unit v (M.values fixed unit v) (by simp [setAt])]
    · have keep : setAt fixed z (M.values fixed unit z) v = fixed v := by simp [setAt, same]
      cases assigned : fixed v with
      | some x =>
        rw [values_of_fixed M _ unit v x (keep.trans assigned),
          values_of_fixed M fixed unit v x assigned]
      | none =>
        rw [values_of_free M _ unit v (keep.trans assigned), values_of_free M fixed unit v assigned]
        apply congrArg (M.mechanism unit v)
        funext u
        by_cases parent : M.graph.edge u v = true
        · rw [dite_eq_left parent, dite_eq_left parent]
          have smaller : M.graph.rank u < rank := bound ▸ M.graph.edge_increases _ _ parent
          exact ih (M.graph.rank u) smaller u rfl
        · rw [dite_eq_right parent, dite_eq_right parent]

private theorem mass_le_of_imp (event larger : Ω → Bool)
    (includes : ∀ unit, event unit = true → larger unit = true) :
    Probability.FiniteMass.mass M.atoms M.weight event ≤
      Probability.FiniteMass.mass M.atoms M.weight larger := by
  have nonnegative := M.nonnegative
  unfold Probability.FiniteMass.mass
  generalize M.atoms = atoms at nonnegative
  induction atoms with
  | nil => exact Rat.le_refl
  | cons unit rest ih =>
    have head : (if event unit then M.weight unit else 0) ≤
        (if larger unit then M.weight unit else 0) := by
      cases holds : event unit
      · cases larger unit
        · exact Rat.le_refl
        · exact nonnegative unit List.mem_cons_self
      · simp [includes unit holds]
    have tail := ih fun other member => nonnegative other (List.mem_cons_of_mem unit member)
    simp only [List.map_cons, List.sum_cons]
    exact Rat.le_trans (Rat.add_le_add_right.mpr head) (Rat.add_le_add_left.mpr tail)

/-- Positive mass of an event with `z = value` in the natural regime gives the
event positive mass after setting `z = value`. -/
theorem regime_positive_of_natural (fixed : Setting n) (z : Fin n) (free : fixed z = none)
    (value : Bool) (event : (Fin n → Bool) → Bool)
    (observed : 0 < M.regimeMass fixed (fun v => decide (v z = value) && event v)) :
    0 < M.regimeMass (setAt fixed z value) event := by
  apply Std.lt_of_lt_of_le observed
  apply mass_le_of_imp
  intro unit holds
  obtain ⟨natural, happens⟩ := Bool.and_eq_true_iff.mp holds
  have equal : M.values fixed unit z = value := of_decide_eq_true natural
  rw [← equal, M.values_set_natural fixed z free unit]
  exact happens

theorem regimeMass_mono (fixed : Setting n) {event larger : (Fin n → Bool) → Bool}
    (includes : ∀ v, event v = true → larger v = true) :
    M.regimeMass fixed event ≤ M.regimeMass fixed larger :=
  M.mass_le_of_imp _ _ fun unit => includes (M.values fixed unit)

/-- The natural value of `z` and the responses after setting `z`, with the
interventions `fixed` already applied. -/
def exchangeModel (fixed : Setting n) (z : Fin n) (outcome : (Fin n → Bool) → Y)
    (evidence : (Fin n → Bool) → W) : Model Ω Bool Y W where
  atoms := M.atoms
  weight := M.weight
  nonnegative := M.nonnegative
  normalized := M.normalized
  observe unit := M.values fixed unit z
  respond value unit :=
    (outcome (M.values (setAt fixed z value) unit), evidence (M.values (setAt fixed z value) unit))

variable [DecidableEq Y] [DecidableEq W]

theorem exchange_observational_joint (fixed : Setting n) (z : Fin n) (free : fixed z = none)
    (outcome : (Fin n → Bool) → Y) (evidence : (Fin n → Bool) → W) (value : Bool) (y : Y) (w : W) :
    (M.exchangeModel fixed z outcome evidence).observationalJointMass value y w =
      M.regimeMass fixed (fun v => decide (v z = value ∧ outcome v = y ∧ evidence v = w)) := by
  unfold Model.observationalJointMass Model.mass regimeMass
  apply congrArg
  funext unit
  simp only [exchangeModel, M.values_set_natural fixed z free unit, Prod.mk.injEq]

omit [DecidableEq Y] in
theorem exchange_observational_covariate (fixed : Setting n) (z : Fin n) (free : fixed z = none)
    (outcome : (Fin n → Bool) → Y) (evidence : (Fin n → Bool) → W) (value : Bool) (w : W) :
    (M.exchangeModel fixed z outcome evidence).observationalCovariateMass value w =
      M.regimeMass fixed (fun v => decide (v z = value ∧ evidence v = w)) := by
  unfold Model.observationalCovariateMass Model.mass regimeMass
  apply congrArg
  funext unit
  simp only [exchangeModel, M.values_set_natural fixed z free unit]

theorem exchange_set_joint (fixed : Setting n) (z : Fin n)
    (outcome : (Fin n → Bool) → Y) (evidence : (Fin n → Bool) → W) (value : Bool) (y : Y) (w : W) :
    (M.exchangeModel fixed z outcome evidence).setJointMass value y w =
      M.regimeMass (setAt fixed z value) (fun v => decide (outcome v = y ∧ evidence v = w)) := by
  unfold Model.setJointMass Model.mass regimeMass
  apply congrArg
  funext unit
  simp only [exchangeModel, Prod.mk.injEq]

omit [DecidableEq Y] in
theorem exchange_set_covariate (fixed : Setting n) (z : Fin n)
    (outcome : (Fin n → Bool) → Y) (evidence : (Fin n → Bool) → W) (value : Bool) (w : W) :
    (M.exchangeModel fixed z outcome evidence).setCovariateMass value w =
      M.regimeMass (setAt fixed z value) (fun v => decide (evidence v = w)) := by
  unfold Model.setCovariateMass Model.mass regimeMass
  rfl

/-- Rule 2 at a supported cell. The left side sets `z` and the right side
observes it. Rewriting the left side into the right side is line 5 of
Algorithm 2, and the converse rewriting is line 9. -/
theorem rule_two_exchange (fixed : Setting n) (z : Fin n) (free : fixed z = none)
    (outcome : (Fin n → Bool) → Y) (evidence : (Fin n → Bool) → W) (value : Bool) (y : Y) (w : W)
    (observed : 0 < M.regimeMass fixed (fun v => decide (v z = value ∧ evidence v = w)))
    (independent : (M.exchangeModel fixed z outcome evidence).independentAt value y w) :
    0 < M.regimeMass (setAt fixed z value) (fun v => decide (evidence v = w)) ∧
      M.regimeMass (setAt fixed z value) (fun v => decide (outcome v = y ∧ evidence v = w)) /
          M.regimeMass (setAt fixed z value) (fun v => decide (evidence v = w)) =
        M.regimeMass fixed (fun v => decide (v z = value ∧ outcome v = y ∧ evidence v = w)) /
          M.regimeMass fixed (fun v => decide (v z = value ∧ evidence v = w)) := by
  rw [← M.exchange_observational_covariate fixed z free outcome evidence] at observed
  rw [← M.exchange_set_covariate fixed z outcome evidence,
    ← M.exchange_set_joint fixed z outcome evidence,
    ← M.exchange_observational_joint fixed z free outcome evidence,
    ← M.exchange_observational_covariate fixed z free outcome evidence]
  have action := action_evidence_positive_of_observational_evidence _ value w observed
  exact ⟨action, Model.supported_action_observation_exchange _ value y w observed action independent⟩

end SCM

private theorem sum_scale_right {A : Type} (values : List A) (term : A → Rat) (c : Rat) :
    (values.map fun a => term a * c).sum = (values.map term).sum * c := by
  induction values with
  | nil => simp [Rat.zero_mul]
  | cons a rest ih => simp [ih, Rat.add_mul]

/-- Line 11 when the identified joint is a conditional kernel times a factor
that does not involve the outcome. -/
theorem normalize_kernel_product (outcomes : List Y) (kernel : Y → Rat) (scale : Rat)
    (normalized : (outcomes.map kernel).sum = 1) (support : scale ≠ 0) (y : Y) :
    kernel y * scale / (outcomes.map fun value => kernel value * scale).sum = kernel y := by
  rw [sum_scale_right, normalized, Rat.one_mul, Rat.mul_div_cancel support]

variable [DecidableEq Y] [DecidableEq W]

/-- Example 4's pattern. Line 5 moves the action on `a` into the evidence,
line 9 moves the observation of `e` into the actions, and line 11 normalizes
the identified joint. The other actions `prior` are applied throughout. -/
theorem exchanges_then_normalize (M : SCM n Ω) (prior : Setting n) (a e : Fin n)
    (freeA : prior a = none) (freeE : prior e = none)
    (outcome : (Fin n → Bool) → Y) (rest : (Fin n → Bool) → W)
    (valueA valueE : Bool) (y : Y) (r : W)
    (positive : 0 < M.regimeMass prior
      (fun v => decide (v a = valueA ∧ v e = valueE ∧ rest v = r)))
    (exchangeA : (M.exchangeModel prior a outcome (fun v => (v e, rest v))).independentAt
      valueA y (valueE, r))
    (exchangeE : (M.exchangeModel prior e outcome (fun v => (v a, rest v))).independentAt
      valueE y (valueA, r))
    (outcomes : List Y) (unique : outcomes.Nodup)
    (exhaustive : ∀ unit ∈ M.atoms, outcome (M.values (setAt prior e valueE) unit) ∈ outcomes)
    (joint : Y → Rat)
    (identified : ∀ value, joint value = M.regimeMass (setAt prior e valueE)
      (fun v => decide (outcome v = value ∧ (v a, rest v) = (valueA, r)))) :
    0 < (outcomes.map joint).sum ∧
      joint y / (outcomes.map joint).sum =
        M.regimeMass (setAt prior a valueA)
            (fun v => decide (outcome v = y ∧ (v e, rest v) = (valueE, r))) /
          M.regimeMass (setAt prior a valueA) (fun v => decide ((v e, rest v) = (valueE, r))) := by
  have observedA : 0 < M.regimeMass prior
      (fun v => decide (v a = valueA ∧ (v e, rest v) = (valueE, r))) := by
    rw [M.regimeMass_congr prior (second := fun v => decide (v a = valueA ∧ v e = valueE ∧
      rest v = r)) (fun v => by simp only [Prod.mk.injEq])]
    exact positive
  have observedE : 0 < M.regimeMass prior
      (fun v => decide (v e = valueE ∧ (v a, rest v) = (valueA, r))) := by
    rw [M.regimeMass_congr prior (second := fun v => decide (v a = valueA ∧ v e = valueE ∧
      rest v = r)) (fun v => by simp only [Prod.mk.injEq, decide_eq_decide]; grind)]
    exact positive
  obtain ⟨_, flipA⟩ := M.rule_two_exchange prior a freeA outcome (fun v => (v e, rest v))
    valueA y (valueE, r) observedA exchangeA
  obtain ⟨evidenceE, flipE⟩ := M.rule_two_exchange prior e freeE outcome (fun v => (v a, rest v))
    valueE y (valueA, r) observedE exchangeE
  have sameJoint : M.regimeMass prior
      (fun v => decide (v e = valueE ∧ outcome v = y ∧ (v a, rest v) = (valueA, r))) =
      M.regimeMass prior
        (fun v => decide (v a = valueA ∧ outcome v = y ∧ (v e, rest v) = (valueE, r))) :=
    M.regimeMass_congr prior (fun v => by simp only [Prod.mk.injEq, decide_eq_decide]; grind)
  have sameEvidence : M.regimeMass prior
      (fun v => decide (v e = valueE ∧ (v a, rest v) = (valueA, r))) =
      M.regimeMass prior (fun v => decide (v a = valueA ∧ (v e, rest v) = (valueE, r))) :=
    M.regimeMass_congr prior (fun v => by simp only [Prod.mk.injEq, decide_eq_decide]; grind)
  have total : (outcomes.map joint).sum =
      M.regimeMass (setAt prior e valueE) (fun v => decide ((v a, rest v) = (valueA, r))) := by
    have cells := joint_sum_eq_evidence_mass (M.exchangeModel prior e outcome
      (fun v => (v a, rest v))) valueE (valueA, r) outcomes unique exhaustive
    rw [M.exchange_set_covariate prior e outcome] at cells
    rw [← cells]
    apply congrArg List.sum
    apply List.map_congr_left
    intro value _
    rw [identified value, M.exchange_set_joint prior e outcome]
  rw [total]
  refine ⟨evidenceE, ?_⟩
  rw [identified y, flipE, sameJoint, sameEvidence, ← flipA]

end

end OpenCausalScience.Papers.JaberEtAl2022.CidpExchange
