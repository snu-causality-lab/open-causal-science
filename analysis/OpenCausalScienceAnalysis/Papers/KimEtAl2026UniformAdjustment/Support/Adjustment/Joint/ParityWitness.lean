import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact binary parity-chain laws used in eq:parity-law of the NP adjustment draft.
A chain state is its next latent spin; initial and successive latent spins are
fair. The noisy copy/noisy parity kernels below give the displayed probabilities
without assuming the claimed closed form. The collider list is ordered from
the terminal end back to the starting observation. A missing observation is
integrated out in the recursion.
-/

namespace NPAdjustment.Parity

noncomputable section

def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem spin_false : spin false = -1 := rfl
@[simp] theorem spin_true : spin true = 1 := rfl

def half : ℝ := 1 / 2

def copyChannel (κ : ℝ) (t r : Bool) : ℝ :=
  half * (1 + κ * spin r * spin t)

def parityChannel (ρ : ℝ) (old next c : Bool) : ℝ :=
  half * (1 + ρ * spin old * spin next * spin c)

theorem copyChannel_normalized (κ : ℝ) (t : Bool) :
    copyChannel κ t false + copyChannel κ t true = 1 := by
  simp only [copyChannel, spin_false, spin_true, half]
  ring

theorem parityChannel_normalized (ρ : ℝ) (old next : Bool) :
    parityChannel ρ old next false + parityChannel ρ old next true = 1 := by
  simp only [parityChannel, spin_false, spin_true, half]
  ring

theorem copyChannel_one (t r : Bool) :
    copyChannel 1 t r = if t = r then 1 else 0 := by
  cases t <;> cases r <;> norm_num [copyChannel, half]

theorem parityChannel_half_pos (old next c : Bool) :
    0 < parityChannel half old next c := by
  cases old <;> cases next <;> cases c <;> norm_num [parityChannel, half]

/-- Joint mass of the observations seen so far and the next latent spin. -/
def advance (ρ : ℝ) (m : Bool → ℝ) (c next : Bool) : ℝ :=
  half * (m false * parityChannel ρ false next c +
          m true * parityChannel ρ true next c)

/-- The moment representation of a two-state mass; it is not assumed of the law. -/
def shape (w a : ℝ) (t : Bool) : ℝ := w * (1 + a * spin t)

theorem advance_shape (ρ w a : ℝ) (c t : Bool) :
    advance ρ (shape w a) c t = shape (w * half) (a * ρ * spin c) t := by
  simp only [advance, shape, parityChannel, spin_true, spin_false, half]
  ring

theorem advance_shape_unobserved (ρ w a : ℝ) (t : Bool) :
    advance ρ (shape w a) false t + advance ρ (shape w a) true t = shape w 0 t := by
  rw [advance_shape, advance_shape]
  simp only [shape, spin_true, spin_false, half]
  ring

def initialMass (κ : ℝ) (r : Option Bool) (t : Bool) : ℝ :=
  match r with
  | some q => half * copyChannel κ t q
  | none => half * (copyChannel κ t false + copyChannel κ t true)

/--
A path law with an arbitrary subset of observations kept. This recursion sums
over the latent predecessor at each edge; a 'none' also sums over both values
of the omitted observation. κ = ρ gives the bidirected-starting construction.
κ = 1 makes the first observation a fair starting spin and gives the
directed-starting construction (κ = 1 and no parity step gives the direct parent).
-/
def partialMass (ρ κ : ℝ) (r : Option Bool) : List (Option Bool) → Bool → ℝ
  | [], t => initialMass κ r t
  | some c :: cs, t => advance ρ (partialMass ρ κ r cs) c t
  | none :: cs, t =>
      advance ρ (partialMass ρ κ r cs) false t +
      advance ρ (partialMass ρ κ r cs) true t

def observedCount (r : Option Bool) : List (Option Bool) → ℕ
  | [] => if r.isSome then 1 else 0
  | some _ :: cs => observedCount r cs + 1
  | none :: cs => observedCount r cs

def amplitude (ρ κ : ℝ) (r : Option Bool) : List (Option Bool) → ℝ
  | [] => match r with
    | some q => κ * spin q
    | none => 0
  | some c :: cs => amplitude ρ κ r cs * ρ * spin c
  | none :: _ => 0

theorem partialMass_closed (ρ κ : ℝ) (r : Option Bool) (cs : List (Option Bool)) :
    partialMass ρ κ r cs =
      shape (half ^ (observedCount r cs + 1)) (amplitude ρ κ r cs) := by
  induction cs with
  | nil =>
      funext t
      cases r <;> simp [partialMass, initialMass, copyChannel,
        observedCount, amplitude, shape, pow_succ,
        half] <;> ring
  | cons c cs ih =>
      funext t
      cases c with
      | none =>
          simpa only [partialMass, observedCount, amplitude, ih] using
            advance_shape_unobserved ρ (half ^ (observedCount r cs + 1))
              (amplitude ρ κ r cs) t
      | some c =>
          simpa only [partialMass, observedCount, amplitude, ih, pow_succ] using
            advance_shape ρ (half ^ (observedCount r cs + 1))
              (amplitude ρ κ r cs) c t

private theorem advance_add (ρ : ℝ) (m n : Bool → ℝ) (c t : Bool) :
    advance ρ (fun u => m u + n u) c t =
      advance ρ m c t + advance ρ n c t := by
  simp only [advance]
  ring

/-- Forgetting the starting observation equals summing its two possible values. -/
theorem marginalize_initial (ρ κ : ℝ) (cs : List (Option Bool)) (t : Bool) :
    partialMass ρ κ none cs t =
      partialMass ρ κ (some false) cs t + partialMass ρ κ (some true) cs t := by
  induction cs generalizing t with
  | nil =>
      simp only [partialMass, initialMass, mul_add]
  | cons c cs ih =>
      have ih_f : partialMass ρ κ none cs =
          fun u => partialMass ρ κ (some false) cs u + partialMass ρ κ (some true) cs u :=
        funext ih
      cases c with
      | none =>
          simp only [partialMass, ih_f, advance_add]
          ring
      | some c =>
          simp only [partialMass, ih_f, advance_add]

/-- Forgetting an arbitrary collider equals summing its two possible values. -/
theorem marginalize_collider (ρ κ : ℝ) (r : Option Bool)
    (front back : List (Option Bool)) (t : Bool) :
    partialMass ρ κ r (front ++ none :: back) t =
      partialMass ρ κ r (front ++ some false :: back) t +
        partialMass ρ κ r (front ++ some true :: back) t := by
  induction front generalizing t with
  | nil => rfl
  | cons c front ih =>
      have ih_f : partialMass ρ κ r (front ++ none :: back) =
          fun u => partialMass ρ κ r (front ++ some false :: back) u +
            partialMass ρ κ r (front ++ some true :: back) u := funext ih
      cases c with
      | none =>
          simp only [List.cons_append, partialMass, ih_f, advance_add]
          ring
      | some c =>
          simp only [List.cons_append, partialMass, ih_f, advance_add]

theorem full_observedCount (r : Bool) (cs : List Bool) :
    observedCount (some r) (cs.map some) = cs.length + 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, observedCount, ih, List.length_cons]

theorem full_amplitude (ρ κ : ℝ) (r : Bool) (cs : List Bool) :
    amplitude ρ κ (some r) (cs.map some) =
      κ * ρ ^ cs.length * spin r * (cs.map spin).prod := by
  induction cs with
  | nil => simp [amplitude]
  | cons c cs ih =>
      simp only [List.map_cons, amplitude, ih, List.length_cons, List.prod_cons, pow_succ]
      ring

/-- Exact joint law of all observed spins and the terminal signal. -/
theorem fullMass_closed (ρ κ : ℝ) (r : Bool) (cs : List Bool) (t : Bool) :
    partialMass ρ κ (some r) (cs.map some) t =
      half ^ (cs.length + 2) *
        (1 + (κ * ρ ^ cs.length) * spin t * (spin r * (cs.map spin).prod)) := by
  rw [partialMass_closed, full_observedCount, full_amplitude]
  simp only [shape]
  ring

theorem omitted_initial_zero (ρ κ : ℝ) (cs : List (Option Bool)) :
    amplitude ρ κ none cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [amplitude, ih]

theorem omitted_collider_zero (ρ κ : ℝ) (r : Option Bool) (cs : List (Option Bool))
    (h : none ∈ cs) : amplitude ρ κ r cs = 0 := by
  induction cs with
  | nil => simp at h
  | cons c cs ih =>
      cases c with
      | none => rfl
      | some v =>
          have ht : none ∈ cs := by simpa using h
          simp [amplitude, ih ht]

/-- At least one unobserved coordinate makes the joint mass constant in the terminal spin. -/
theorem omitted_signal_fair (ρ κ : ℝ) (r : Option Bool) (cs : List (Option Bool))
    (h : r = none ∨ none ∈ cs) (t : Bool) :
    partialMass ρ κ r cs t = half ^ (observedCount r cs + 1) := by
  have hzero : amplitude ρ κ r cs = 0 := by
    rcases h with h | h
    · rw [h]
      exact omitted_initial_zero ρ κ cs
    · exact omitted_collider_zero ρ κ r cs h
  rw [partialMass_closed, hzero]
  simp [shape]

theorem observation_mass (ρ κ : ℝ) (r : Option Bool) (cs : List (Option Bool)) :
    partialMass ρ κ r cs true + partialMass ρ κ r cs false =
      half ^ observedCount r cs := by
  rw [partialMass_closed]
  simp only [shape, spin_true, spin_false, pow_succ, half]
  ring

/-- The conditional expectation of the terminal spin, computed from its two masses. -/
theorem conditional_spin_mean (ρ κ : ℝ) (r : Option Bool) (cs : List (Option Bool)) :
    (partialMass ρ κ r cs true - partialMass ρ κ r cs false) /
      (partialMass ρ κ r cs true + partialMass ρ κ r cs false) =
        amplitude ρ κ r cs := by
  rw [observation_mass, partialMass_closed]
  have h : half ^ observedCount r cs ≠ 0 := pow_ne_zero _ (by norm_num [half])
  apply (div_eq_iff h).2
  simp only [shape, spin_true, spin_false, pow_succ, half]
  ring

/-- Independence from any proper subset in finite two-cell form. -/
theorem omitted_joint_factorizes (ρ κ : ℝ) (r : Option Bool) (cs : List (Option Bool))
    (h : r = none ∨ none ∈ cs) (t : Bool) :
    partialMass ρ κ r cs t =
      half * (partialMass ρ κ r cs true + partialMass ρ κ r cs false) := by
  rw [omitted_signal_fair ρ κ r cs h t, observation_mass, pow_succ]
  exact mul_comm _ _

theorem conditional_spin_mean_full (ρ κ : ℝ) (r : Bool) (cs : List Bool) :
    (partialMass ρ κ (some r) (cs.map some) true -
      partialMass ρ κ (some r) (cs.map some) false) /
      (partialMass ρ κ (some r) (cs.map some) true +
        partialMass ρ κ (some r) (cs.map some) false) =
      κ * ρ ^ cs.length * spin r * (cs.map spin).prod := by
  rw [conditional_spin_mean, full_amplitude]

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> norm_num

theorem spin_prod_mul_self (cs : List Bool) :
    (cs.map spin).prod * (cs.map spin).prod = 1 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.prod_cons]
      calc
        _ = (spin c * spin c) * ((cs.map spin).prod * (cs.map spin).prod) := by ring
        _ = 1 := by rw [spin_mul_self, ih, one_mul]

/-- Pointwise square of the full conditional mean, the input to the variance calculation. -/
theorem full_amplitude_square (ρ κ : ℝ) (r : Bool) (cs : List Bool) :
    amplitude ρ κ (some r) (cs.map some) ^ 2 = (κ * ρ ^ cs.length) ^ 2 := by
  rw [full_amplitude]
  calc
    _ = (κ * ρ ^ cs.length) ^ 2 *
          (spin r * spin r) * ((cs.map spin).prod * (cs.map spin).prod) := by ring
    _ = _ := by rw [spin_mul_self, spin_prod_mul_self, mul_one, mul_one]

/-- Exact marginal mass of a full observed row, uniform over its bits. -/
theorem full_observation_mass (ρ κ : ℝ) (r : Bool) (cs : List Bool) :
    partialMass ρ κ (some r) (cs.map some) true +
      partialMass ρ κ (some r) (cs.map some) false =
        half ^ (cs.length + 1) := by
  rw [observation_mass, full_observedCount]

/-- Averaging a function over all length-n assignments with fair product weights. -/
def fairAverage (f : List Bool → ℝ) : ℕ → ℝ
  | 0 => f []
  | n + 1 => half *
      (fairAverage (fun cs => f (false :: cs)) n + fairAverage (fun cs => f (true :: cs)) n)

theorem fairAverage_constant (f : List Bool → ℝ) (z : ℝ) (n : ℕ)
    (h : ∀ cs, cs.length = n → f cs = z) :
    fairAverage f n = z := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
      rw [fairAverage, ih _ (fun cs hc => h (false :: cs) (by simp [hc])),
        ih _ (fun cs hc => h (true :: cs) (by simp [hc]))]
      simp only [half]
      ring

theorem fairAverage_add (f g : List Bool → ℝ) (n : ℕ) :
    fairAverage (fun cs => f cs + g cs) n = fairAverage f n + fairAverage g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
      simp only [fairAverage, ih]
      ring

/-- Variance of the regression on the entire observed parity path, under its marginal law. -/
theorem full_regression_variance (ρ κ : ℝ) (n : ℕ) :
    (half * (fairAverage (fun cs => amplitude ρ κ (some false) (cs.map some) ^ 2) n +
               fairAverage (fun cs => amplitude ρ κ (some true) (cs.map some) ^ 2) n)) -
      (half * (fairAverage (fun cs => amplitude ρ κ (some false) (cs.map some)) n +
                 fairAverage (fun cs => amplitude ρ κ (some true) (cs.map some)) n)) ^ 2 =
        (κ * ρ ^ n) ^ 2 := by
  have hsecond (r : Bool) :
      fairAverage (fun cs => amplitude ρ κ (some r) (cs.map some) ^ 2) n =
        (κ * ρ ^ n) ^ 2 := by
    apply fairAverage_constant
    intro cs hcs
    rw [full_amplitude_square, hcs]
  have hmean :
      fairAverage (fun cs => amplitude ρ κ (some false) (cs.map some)) n +
        fairAverage (fun cs => amplitude ρ κ (some true) (cs.map some)) n = 0 := by
    rw [← fairAverage_add]
    apply fairAverage_constant
    intro cs _
    rw [full_amplitude, full_amplitude]
    simp only [spin_false, spin_true]
    ring
  rw [hsecond false, hsecond true, hmean]
  simp only [half]
  ring

private theorem advance_nonneg (m : Bool → ℝ) (h : ∀ t, 0 ≤ m t) (c t : Bool) :
    0 ≤ advance half m c t := by
  unfold advance
  exact mul_nonneg (by norm_num [half]) (add_nonneg
    (mul_nonneg (h false) (le_of_lt (parityChannel_half_pos false t c)))
    (mul_nonneg (h true) (le_of_lt (parityChannel_half_pos true t c))))

private theorem advance_pos (m : Bool → ℝ) (hn : ∀ t, 0 ≤ m t)
    (hp : 0 < m false ∨ 0 < m true) (c t : Bool) :
    0 < advance half m c t := by
  unfold advance
  apply mul_pos (by norm_num [half])
  rcases hp with hp | hp
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hp (parityChannel_half_pos false t c))
      (mul_nonneg (hn true) (le_of_lt (parityChannel_half_pos true t c)))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (hn false) (le_of_lt (parityChannel_half_pos false t c)))
      (mul_pos hp (parityChannel_half_pos true t c))

theorem bidirected_fullMass_pos (r : Bool) (cs : List Bool) (t : Bool) :
    0 < partialMass half half (some r) (cs.map some) t := by
  induction cs generalizing t with
  | nil =>
      cases r <;> cases t <;> norm_num [partialMass, initialMass, copyChannel, half]
  | cons c cs ih =>
      simp only [List.map_cons, partialMass]
      exact advance_pos _ (fun t => le_of_lt (ih t)) (Or.inl (ih false)) c t

theorem directed_fullMass_nonneg (r : Bool) (cs : List Bool) (t : Bool) :
    0 ≤ partialMass half 1 (some r) (cs.map some) t := by
  induction cs generalizing t with
  | nil =>
      cases r <;> cases t <;> norm_num [partialMass, initialMass, copyChannel, half]
  | cons c cs ih =>
      simp only [List.map_cons, partialMass]
      exact advance_nonneg _ ih c t

/-- Positive observed joint cells after at least one noisy parity channel. -/
theorem directed_fullMass_pos (r c : Bool) (cs : List Bool) (t : Bool) :
    0 < partialMass half 1 (some r) ((c :: cs).map some) t := by
  simp only [List.map_cons, partialMass]
  apply advance_pos _ (directed_fullMass_nonneg r cs)
  have hsum := observation_mass half 1 (some r) (cs.map some)
  have hpos : 0 < half ^ observedCount (some r) (cs.map some) :=
    pow_pos (by norm_num [half]) _
  by_cases hfalse : 0 < partialMass half 1 (some r) (cs.map some) false
  · exact Or.inl hfalse
  · right
    by_contra htrue
    have hnonpos := add_nonpos (le_of_not_gt htrue) (le_of_not_gt hfalse)
    rw [hsum] at hnonpos
    exact (not_lt_of_ge hnonpos) hpos

#print axioms copyChannel_normalized
#print axioms parityChannel_normalized
#print axioms copyChannel_one
#print axioms fullMass_closed
#print axioms omitted_signal_fair
#print axioms marginalize_initial
#print axioms marginalize_collider
#print axioms omitted_joint_factorizes
#print axioms conditional_spin_mean_full
#print axioms full_amplitude_square
#print axioms full_observation_mass
#print axioms full_regression_variance
#print axioms bidirected_fullMass_pos
#print axioms directed_fullMass_pos

end

end NPAdjustment.Parity
