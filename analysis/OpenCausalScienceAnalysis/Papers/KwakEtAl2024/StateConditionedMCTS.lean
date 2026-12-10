module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# State-conditioned action abstraction (Kwak et al., UAI 2024)

Source: PMLR 244:2076–2093, <https://proceedings.mlr.press/v244/kwak24a.html>.
The proceedings PDF has SHA-256 `c9498bbe9512c885b4321fe4d5d7f35b5905ec3f2941228a962e762cec486408`.
The OCS analysis package pins Lean 4.36 and Mathlib.

* Definition 2.1 and Eqs. (5)–(6): for deterministic transitions, the
  conditional identity equates successors of supported completions. Full action
  support extends that equality to all completions in the fiber. The corresponding
  finite stochastic-kernel extension equates full successor distributions.
* Section 3.3, Eqs. (10)–(11): on a finite rectangular action space at a fixed
  state, marginalization preserves total prior mass and inverts uniform lifting.
  These algebraic identities apply in particular to nonnegative normalized weights.
  The branching factor is divided by the product of the dropped cardinalities.
* Comparing Eq. (1) with Eq. (9), singleton fibers give the same PUCT score.
  Pooling can change the maximizing action because the prior and visits are both
  aggregated. The score comparison uses a fixed search snapshot.
* Under exact transition preservation at every state, the state-reward model of
  §2.1 has the same finite-horizon Bellman values after a surjective abstraction.
  The abstract action type can vary with the state. The finite-state stochastic
  extension replaces deterministic successors with exact expectations.
* The zero-support example shows that uniform completion in Eq. (11) can
  reduce successor reward when CSI holds only on the behavior support.

Learned-mask accuracy and empirical MCTS performance require separate evidence.
-/

@[expose] public section

open scoped BigOperators

namespace OpenCausalScienceAnalysis.Papers.KwakEtAl2024.StateConditionedMCTS

section AtState

variable {Kept Dropped : Type*} [Fintype Dropped]

/-- Equation (10). A full action is indexed by its kept and dropped coordinates. -/
def marginal (mass : Kept × Dropped → ℝ) (kept : Kept) : ℝ :=
  ∑ dropped, mass (kept, dropped)

theorem marginal_preserves_total_mass [Fintype Kept] (mass : Kept × Dropped → ℝ) :
    (∑ kept, marginal mass kept) = ∑ full, mass full := by
  exact (Fintype.sum_prod_type mass).symm

theorem marginal_nonnegative (mass : Kept × Dropped → ℝ) (hMass : ∀ a, 0 ≤ mass a)
    (kept : Kept) : 0 ≤ marginal mass kept :=
  Finset.sum_nonneg fun dropped _ => hMass (kept, dropped)

/-- Equation (11). All completions share the weight of the abstract action uniformly. -/
noncomputable def uniformLift (abstractMass : Kept → ℝ) (full : Kept × Dropped) : ℝ :=
  abstractMass full.1 / Fintype.card Dropped

theorem uniformLift_nonnegative (abstractMass : Kept → ℝ) (hMass : ∀ k, 0 ≤ abstractMass k)
    (full : Kept × Dropped) : 0 ≤ uniformLift abstractMass full :=
  div_nonneg (hMass full.1) (Nat.cast_nonneg' _)

theorem marginal_uniformLift [Nonempty Dropped] (abstractMass : Kept → ℝ) (kept : Kept) :
    marginal (uniformLift (Dropped := Dropped) abstractMass) kept = abstractMass kept := by
  have hcard : (Fintype.card Dropped : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Dropped ≠ 0)
  simp only [marginal, uniformLift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem uniformLift_preserves_total_mass [Fintype Kept] [Nonempty Dropped]
    (abstractMass : Kept → ℝ) :
    (∑ full, uniformLift (Dropped := Dropped) abstractMass full) = ∑ kept, abstractMass kept := by
  rw [← marginal_preserves_total_mass]
  simp_rw [marginal_uniformLift]

/-- Expectations of fiber-constant payoffs are unchanged by Eq. (10). -/
theorem marginal_preserves_expectation [Fintype Kept] (mass : Kept × Dropped → ℝ)
    (abstractPayoff : Kept → ℝ) :
    (∑ full, mass full * abstractPayoff full.1) =
      ∑ kept, marginal mass kept * abstractPayoff kept := by
  rw [Fintype.sum_prod_type]
  simp only [marginal, Finset.sum_mul]

/-- Equation (11) also preserves the expectation of any payoff that factors through the mask. -/
theorem uniformLift_preserves_expectation [Fintype Kept] [Nonempty Dropped]
    (abstractMass abstractPayoff : Kept → ℝ) :
    (∑ full : Kept × Dropped, uniformLift abstractMass full * abstractPayoff full.1) =
      ∑ kept, abstractMass kept * abstractPayoff kept := by
  rw [marginal_preserves_expectation]
  simp_rw [marginal_uniformLift]

variable {State : Type*}

/-- Kernel averaged over behavior-supported completions of a kept action.
At positive marginal mass this is the conditional law on the right of Eq. (6). -/
noncomputable def conditionalKernel (mass : Kept × Dropped → ℝ)
    (kernel : Kept × Dropped → State → ℝ) (kept : Kept) (successor : State) : ℝ :=
  (∑ dropped, mass (kept, dropped) * kernel (kept, dropped) successor) / marginal mass kept

theorem conditional_kernel_nonnegative (mass : Kept × Dropped → ℝ)
    (kernel : Kept × Dropped → State → ℝ) (hMass : ∀ a, 0 ≤ mass a)
    (hKernel : ∀ a successor, 0 ≤ kernel a successor) (kept : Kept) (successor : State) :
    0 ≤ conditionalKernel mass kernel kept successor :=
  div_nonneg
    (Finset.sum_nonneg fun dropped _ => mul_nonneg (hMass (kept, dropped))
      (hKernel (kept, dropped) successor))
    (marginal_nonnegative mass hMass kept)

theorem conditional_kernel_normalized [Fintype State] (mass : Kept × Dropped → ℝ)
    (kernel : Kept × Dropped → State → ℝ) (kernelTotal : ∀ a, ∑ s, kernel a s = 1)
    (kept : Kept) (positiveFiber : 0 < marginal mass kept) :
    (∑ successor, conditionalKernel mass kernel kept successor) = 1 := by
  simp only [conditionalKernel]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, kernelTotal, mul_one]
  exact div_self positiveFiber.ne'

/-- Def. 2.1/Eq. (5) for a stochastic kernel conditional on a fixed source state.
The quantified positive action mass retains the support clause in the definition. -/
def SupportedKernelCSI (mass : Kept × Dropped → ℝ)
    (kernel : Kept × Dropped → State → ℝ) : Prop :=
  ∀ kept dropped, 0 < mass (kept, dropped) → ∀ successor,
    kernel (kept, dropped) successor = conditionalKernel mass kernel kept successor

theorem kernels_agree_on_supported_completions (mass : Kept × Dropped → ℝ)
    (kernel : Kept × Dropped → State → ℝ) (hCSI : SupportedKernelCSI mass kernel)
    (kept : Kept) (first second : Dropped)
    (hFirst : 0 < mass (kept, first)) (hSecond : 0 < mass (kept, second)) :
    kernel (kept, first) = kernel (kept, second) := by
  funext successor
  exact (hCSI kept first hFirst successor).trans (hCSI kept second hSecond successor).symm

theorem supported_kernel_csi_iff_fiber_agreement (mass : Kept × Dropped → ℝ)
    (kernel : Kept × Dropped → State → ℝ) (hMass : ∀ a, 0 ≤ mass a) :
    SupportedKernelCSI mass kernel ↔
      ∀ kept first second, 0 < mass (kept, first) → 0 < mass (kept, second) →
        kernel (kept, first) = kernel (kept, second) := by
  constructor
  · exact kernels_agree_on_supported_completions mass kernel
  · intro hAgreement kept dropped hPositive successor
    have hMarginal : 0 < marginal mass kept :=
      Finset.sum_pos' (fun other _ => hMass (kept, other))
        ⟨dropped, Finset.mem_univ dropped, hPositive⟩
    apply (eq_div_iff hMarginal.ne').2
    rw [mul_comm, marginal, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro other _
    by_cases hOther : 0 < mass (kept, other)
    · rw [hAgreement kept dropped other hPositive hOther]
    · have hZero := le_antisymm (le_of_not_gt hOther) (hMass (kept, other))
      simp [hZero]

/-- Equation (6) extends to every completion when all full actions are supported. -/
theorem kernel_factors_with_full_support (mass : Kept × Dropped → ℝ)
    (kernel : Kept × Dropped → State → ℝ) (hCSI : SupportedKernelCSI mass kernel)
    (fullSupport : ∀ action, 0 < mass action) (full : Kept × Dropped) :
    kernel full = conditionalKernel mass kernel full.1 :=
  funext fun successor => hCSI full.1 full.2 (fullSupport full) successor

variable [DecidableEq State]

/-- The transition kernel of a deterministic successor map. -/
def diracKernel (next : Kept × Dropped → State) (full : Kept × Dropped) (successor : State) : ℝ :=
  if next full = successor then 1 else 0

/-- Conditional probability of a successor in the fiber of `kept`, at one state.
Weights are behavior action masses conditional on that state. The CSI below
only uses the quotient when the completed action lies in positive support. -/
noncomputable def conditionalSuccessor
    (mass : Kept × Dropped → ℝ) (next : Kept × Dropped → State)
    (kept : Kept) (successor : State) : ℝ :=
  conditionalKernel mass (diracKernel next) kept successor

/-- Def. 2.1 / Eq. (5) in the deterministic case. The Dirac law on the left is
the conditional law given the full action. The right conditions only on kept coordinates. -/
def SupportedCSI (mass : Kept × Dropped → ℝ) (next : Kept × Dropped → State) : Prop :=
  ∀ kept dropped, 0 < mass (kept, dropped) → ∀ successor,
    diracKernel next (kept, dropped) successor = conditionalSuccessor mass next kept successor

theorem successors_agree_on_supported_completions
    (mass : Kept × Dropped → ℝ) (next : Kept × Dropped → State)
    (hCSI : SupportedCSI mass next) (kept : Kept) (first second : Dropped)
    (hfirst : 0 < mass (kept, first)) (hsecond : 0 < mass (kept, second)) :
    next (kept, first) = next (kept, second) := by
  by_contra hDifferent
  have h := congrFun
    (kernels_agree_on_supported_completions mass (diracKernel next) hCSI kept first second
      hfirst hsecond) (next (kept, first))
  simp [diracKernel, Ne.symm hDifferent] at h

theorem successors_agree_for_all_completions
    (mass : Kept × Dropped → ℝ) (next : Kept × Dropped → State)
    (hCSI : SupportedCSI mass next) (fullSupport : ∀ action, 0 < mass action)
    (kept : Kept) (first second : Dropped) :
    next (kept, first) = next (kept, second) :=
  successors_agree_on_supported_completions mass next hCSI kept first second
    (fullSupport _) (fullSupport _)

end AtState

section Planning

variable {State : Type*}

private theorem max_eq_of_surjective {Full Abstract : Type*}
    [Fintype Full] [Nonempty Full] [Fintype Abstract] [Nonempty Abstract]
    (projection : Full → Abstract) (onto : Function.Surjective projection)
    (fullPayoff : Full → ℝ) (abstractPayoff : Abstract → ℝ)
    (factors : ∀ full, fullPayoff full = abstractPayoff (projection full)) :
    Finset.univ.sup' Finset.univ_nonempty fullPayoff =
      Finset.univ.sup' Finset.univ_nonempty abstractPayoff := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro action _
    rw [factors action]
    exact Finset.le_sup' abstractPayoff (Finset.mem_univ (projection action))
  · apply Finset.sup'_le
    intro abstractAction _
    obtain ⟨action, ha⟩ := onto abstractAction
    rw [← ha, ← factors action]
    exact Finset.le_sup' fullPayoff (Finset.mem_univ action)

/-- Finite-horizon Bellman recurrence with deterministic transitions and state reward (§2.1).
For a nonnegative discount it gives the maximum achievable trajectory return. -/
noncomputable def optimalValue (Action : State → Type*)
    [∀ s, Fintype (Action s)] [∀ s, Nonempty (Action s)]
    (next : ∀ s, Action s → State) (reward : State → ℝ) (discount : ℝ) : ℕ → State → ℝ
  | 0, _ => 0
  | remaining + 1, s => Finset.univ.sup' Finset.univ_nonempty fun action =>
      reward s + discount * optimalValue Action next reward discount remaining (next s action)

/-- Exact successor factorization through an onto, state-dependent projection
preserves the maximum achievable discounted reward at every finite horizon. -/
theorem optimal_value_preserved {Full : Type*} {Abstract : State → Type*}
    [Fintype Full] [Nonempty Full] [∀ s, Fintype (Abstract s)] [∀ s, Nonempty (Abstract s)]
    (projection : ∀ s, Full → Abstract s) (onto : ∀ s, Function.Surjective (projection s))
    (fullNext : State → Full → State) (abstractNext : ∀ s, Abstract s → State)
    (hNext : ∀ s full, fullNext s full = abstractNext s (projection s full))
    (reward : State → ℝ) (discount : ℝ) (horizon : ℕ) (s : State) :
    optimalValue (fun _ => Full) fullNext reward discount horizon s =
      optimalValue Abstract abstractNext reward discount horizon s := by
  induction horizon generalizing s with
  | zero => rfl
  | succ remaining ih =>
    simp only [optimalValue]
    apply max_eq_of_surjective (projection s) (onto s)
    intro action
    rw [hNext s action, ih]

/-- With full behavior support at every state under consideration, deterministic
CSI gives the exact successor factorization. An arbitrary fixed completion at
each state suffices to construct a value-preserving abstract model. -/
theorem optimal_value_preserved_by_full_support_csi [DecidableEq State]
    {Full : Type*} {Kept Dropped : State → Type*}
    [Fintype Full] [Nonempty Full] [∀ s, Fintype (Kept s)] [∀ s, Nonempty (Kept s)]
    [∀ s, Fintype (Dropped s)]
    (coordinates : ∀ s, Full ≃ Kept s × Dropped s) (completion : ∀ s, Dropped s)
    (fullNext : State → Full → State) (behavior : ∀ s, Kept s × Dropped s → ℝ)
    (hCSI : ∀ s, SupportedCSI (behavior s) (fun pair => fullNext s ((coordinates s).symm pair)))
    (fullSupport : ∀ s pair, 0 < behavior s pair)
    (reward : State → ℝ) (discount : ℝ) (horizon : ℕ) (s : State) :
    optimalValue (fun _ => Full) fullNext reward discount horizon s =
      optimalValue Kept (fun state kept => fullNext state ((coordinates state).symm
        (kept, completion state))) reward discount horizon s := by
  refine optimal_value_preserved (fun state full => (coordinates state full).1) ?_ fullNext _ ?_
    reward discount horizon s
  · intro state kept
    exact ⟨(coordinates state).symm (kept, completion state), by simp⟩
  · intro state full
    have h := successors_agree_for_all_completions (behavior state)
      (fun pair => fullNext state ((coordinates state).symm pair)) (hCSI state) (fullSupport state)
      (coordinates state full).1 (coordinates state full).2 (completion state)
    simpa using h

variable [Fintype State]

/-- Finite-state stochastic extension of §2.1. For a probability kernel and
nonnegative discount, the Bellman recurrence gives the optimal expected return. -/
noncomputable def optimalKernelValue (Action : State → Type*)
    [∀ s, Fintype (Action s)] [∀ s, Nonempty (Action s)]
    (kernel : ∀ s, Action s → State → ℝ) (reward : State → ℝ) (discount : ℝ) : ℕ → State → ℝ
  | 0, _ => 0
  | remaining + 1, s => Finset.univ.sup' Finset.univ_nonempty fun action =>
      reward s + discount * (∑ successor,
        kernel s action successor * optimalKernelValue Action kernel reward discount remaining successor)

/-- Taking a Dirac transition kernel recovers the deterministic recurrence. -/
theorem optimal_kernel_value_dirac [DecidableEq State] (Action : State → Type*)
    [∀ s, Fintype (Action s)] [∀ s, Nonempty (Action s)]
    (next : ∀ s, Action s → State) (reward : State → ℝ) (discount : ℝ)
    (horizon : ℕ) (s : State) :
    optimalKernelValue Action (fun state action successor => if next state action = successor then 1 else 0)
      reward discount horizon s = optimalValue Action next reward discount horizon s := by
  induction horizon generalizing s with
  | zero => rfl
  | succ remaining ih =>
    simp only [optimalKernelValue, optimalValue]
    apply Finset.sup'_congr Finset.univ_nonempty rfl
    intro action _
    simp_rw [ih, ite_mul, one_mul, zero_mul]
    simp

/-- Equality of each full kernel with its projected kernel gives equality of
the finite-horizon Bellman values, including under state-dependent projections. -/
theorem optimal_kernel_value_preserved {Full : Type*} {Abstract : State → Type*}
    [Fintype Full] [Nonempty Full] [∀ s, Fintype (Abstract s)] [∀ s, Nonempty (Abstract s)]
    (projection : ∀ s, Full → Abstract s) (onto : ∀ s, Function.Surjective (projection s))
    (fullKernel : State → Full → State → ℝ) (abstractKernel : ∀ s, Abstract s → State → ℝ)
    (factors : ∀ s full, fullKernel s full = abstractKernel s (projection s full))
    (reward : State → ℝ) (discount : ℝ) (horizon : ℕ) (s : State) :
    optimalKernelValue (fun _ => Full) fullKernel reward discount horizon s =
      optimalKernelValue Abstract abstractKernel reward discount horizon s := by
  induction horizon generalizing s with
  | zero => rfl
  | succ remaining ih =>
    simp only [optimalKernelValue]
    apply max_eq_of_surjective (projection s) (onto s)
    intro action
    simp_rw [factors s action, ih]

/-- Full behavior support extends Eq. (6) to the entire action space. Its
conditional kernel supplies an exact abstract model for finite-horizon planning. -/
theorem optimal_kernel_value_preserved_by_full_support_csi
    {Full : Type*} {Kept Dropped : State → Type*}
    [Fintype Full] [Nonempty Full] [∀ s, Fintype (Kept s)] [∀ s, Nonempty (Kept s)]
    [∀ s, Fintype (Dropped s)]
    (coordinates : ∀ s, Full ≃ Kept s × Dropped s) (completion : ∀ s, Dropped s)
    (fullKernel : State → Full → State → ℝ) (behavior : ∀ s, Kept s × Dropped s → ℝ)
    (hCSI : ∀ s, SupportedKernelCSI (behavior s) (fun pair => fullKernel s ((coordinates s).symm pair)))
    (fullSupport : ∀ s pair, 0 < behavior s pair)
    (reward : State → ℝ) (discount : ℝ) (horizon : ℕ) (s : State) :
    optimalKernelValue (fun _ => Full) fullKernel reward discount horizon s =
      optimalKernelValue Kept (fun state => conditionalKernel (behavior state)
        (fun pair => fullKernel state ((coordinates state).symm pair))) reward discount horizon s := by
  refine optimal_kernel_value_preserved (fun state full => (coordinates state full).1)
    ?_ fullKernel _ ?_ reward discount horizon s
  · intro state kept
    exact ⟨(coordinates state).symm (kept, completion state), by simp⟩
  · intro state full
    simpa using kernel_factors_with_full_support (behavior state)
      (fun pair => fullKernel state ((coordinates state).symm pair)) (hCSI state)
      (fullSupport state) (coordinates state full)

end Planning

section SearchNode

variable {Kept Dropped : Type*} [Fintype Kept] [Fintype Dropped]

/-- The full search node has one action per combination of kept and dropped
values. The abstract node has one action per kept tuple, as in Sec. 3.3. -/
theorem full_branch_count {DroppedIndex : Type*} [Fintype DroppedIndex] [DecidableEq DroppedIndex]
    (Choices : DroppedIndex → Type*) [∀ i, Fintype (Choices i)] :
    Fintype.card (Kept × (∀ i, Choices i)) =
      Fintype.card Kept * ∏ i, Fintype.card (Choices i) := by
  rw [Fintype.card_prod, Fintype.card_pi]

/-- Each dropped factor with at least two possible values contributes at least
a factor of two to the full node's branching count. -/
theorem branching_lower_bound {DroppedIndex : Type*} [Fintype DroppedIndex] [DecidableEq DroppedIndex]
    (Choices : DroppedIndex → Type*) [∀ i, Fintype (Choices i)]
    (twoChoices : ∀ i, 2 ≤ Fintype.card (Choices i)) :
    Fintype.card Kept * 2 ^ Fintype.card DroppedIndex ≤ Fintype.card (Kept × (∀ i, Choices i)) := by
  rw [full_branch_count]
  apply Nat.mul_le_mul_left
  calc
    2 ^ Fintype.card DroppedIndex = ∏ _i : DroppedIndex, (2 : ℕ) := by simp
    _ ≤ ∏ i, Fintype.card (Choices i) := Finset.prod_le_prod fun i _ => twoChoices i

/-- The count of visits in a fiber at a fixed search snapshot. -/
def pooledVisits (visits : Kept × Dropped → ℕ) (kept : Kept) : ℕ :=
  ∑ dropped, visits (kept, dropped)

theorem pooled_visits_preserve_total (visits : Kept × Dropped → ℕ) :
    (∑ kept, pooledVisits visits kept) = ∑ full, visits full :=
  (Fintype.sum_prod_type visits).symm

/-- The score inside the argmax in Eqs. (1) and (9). The exploration coefficient
is supplied by the caller, including when it is a function of the total visits. -/
noncomputable def puctScore {Action : Type*} [Fintype Action]
    (exploration : ℝ) (q prior : Action → ℝ) (visits : Action → ℕ) (action : Action) : ℝ :=
  q action + exploration * prior action * Real.sqrt ↑(∑ child, visits child) / (1 + ↑(visits action))

/-- With a single completion per kept action, Eq. (9) recovers Eq. (1)
for matching action-value estimates and exploration coefficient. -/
theorem puct_agrees_for_singleton_fibers [Unique Dropped] (exploration : ℝ) (q : Kept → ℝ)
    (prior : Kept × Dropped → ℝ) (visits : Kept × Dropped → ℕ) (kept : Kept) (dropped : Dropped) :
    puctScore exploration q (marginal prior) (pooledVisits visits) kept =
      puctScore exploration (fun full => q full.1) prior visits (kept, dropped) := by
  unfold puctScore
  rw [pooled_visits_preserve_total]
  simp [pooledVisits, marginal, Unique.eq_default dropped]

end SearchNode

section PUCTExample

/-- The `false` fiber has more prior mass than the `true` fiber, although
the `true` fiber contains the single action with the largest individual prior. -/
noncomputable def selectionPrior : Bool × Bool → ℝ
  | (false, _) => 3 / 10
  | (true, false) => 2 / 5
  | (true, true) => 0

theorem selection_prior_is_distribution :
    (∀ action, 0 ≤ selectionPrior action) ∧ (∑ action, selectionPrior action) = 1 := by
  constructor
  · rintro ⟨kept, dropped⟩
    cases kept <;> cases dropped <;> norm_num [selectionPrior]
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, selectionPrior]

/-- At an equal-count search snapshot, pooling and taking the PUCT argmax
can select different fibers. All action values are zero, as in a zero-reward
model, so the comparison isolates the exploration term. -/
theorem puct_pooling_can_reverse_selection (exploration : ℝ) (positive : 0 < exploration) :
    let visits : Bool × Bool → ℕ := fun _ => 1
    let fullScore := puctScore exploration (fun _ => 0) selectionPrior visits
    let abstractScore := puctScore exploration (fun _ => 0) (marginal selectionPrior) (pooledVisits visits)
    (∀ action, action ≠ (true, false) → fullScore action < fullScore (true, false)) ∧
      abstractScore true < abstractScore false := by
  have hSqrt : Real.sqrt (4 : ℝ) = 2 := by
    calc
      Real.sqrt (4 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  dsimp only
  constructor
  · rintro ⟨kept, dropped⟩ different
    cases kept <;> cases dropped <;>
      first
      | contradiction
      | norm_num [puctScore, selectionPrior, Fintype.sum_prod_type, Fintype.sum_bool, hSqrt]
        linarith [positive]
  · norm_num [puctScore, pooledVisits, marginal, selectionPrior, Fintype.sum_bool, hSqrt]
    linarith [positive]

end PUCTExample

section SupportExample

/-- At the state being checked, each kept value is observed with positive
probability. The behavior never chooses `true` for the dropped coordinate. -/
noncomputable def behaviorMass (action : Bool × Bool) : ℝ :=
  if action.2 then 0 else 1 / 2

def exampleSuccessor (action : Bool × Bool) : Bool := action.2

noncomputable def nextStateReward (state : Bool) : ℝ := if state then 1 else 0

theorem example_mass_normalized : (∑ full, behaviorMass full) = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, behaviorMass]

theorem example_supported_csi : SupportedCSI behaviorMass exampleSuccessor := by
  intro kept dropped supported successor
  cases dropped with
  | false =>
    cases successor <;>
      norm_num [behaviorMass, exampleSuccessor, diracKernel, conditionalSuccessor, conditionalKernel, marginal,
        Fintype.sum_bool]
  | true => norm_num [behaviorMass] at supported

theorem example_no_exact_abstract_transition :
    ¬ ∃ abstractNext : Bool → Bool, ∀ action, exampleSuccessor action = abstractNext action.1 := by
  rintro ⟨abstractNext, h⟩
  have distinguish := (h (false, false)).trans (h (false, true)).symm
  cases distinguish

/-- With all completions legal, Eq. (11) delivers average successor reward 1/2
for every normalized abstract visit distribution. The full action `(false, true)`
attains successor reward 1. Uniformly completing the masked coordinate loses successor reward. -/
theorem example_uniform_lift_loses_reward (visitDistribution : Bool → ℝ)
    (normalized : ∑ kept, visitDistribution kept = 1) :
    (∑ full, uniformLift (Dropped := Bool) visitDistribution full *
      nextStateReward (exampleSuccessor full)) = 1 / 2 ∧
      nextStateReward (exampleSuccessor (false, true)) = 1 := by
  constructor
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_bool,
      uniformLift, nextStateReward, exampleSuccessor] at normalized ⊢
    linarith
  · norm_num [nextStateReward, exampleSuccessor]

end SupportExample

end OpenCausalScienceAnalysis.Papers.KwakEtAl2024.StateConditionedMCTS

end
