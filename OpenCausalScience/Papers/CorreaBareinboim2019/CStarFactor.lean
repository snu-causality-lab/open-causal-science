module
public import OpenCausalScience.Probability.FiniteMass
public import OpenCausalScience.Probability.FiniteSummation

/-! # C*-factors and their invariance across domains

Correa and Bareinboim, "From Statistical Transportability to Estimating the
Effect of Stochastic Interventions", IJCAI-19, pp. 1661–1667, Equations
(2)–(3) on pages 2–3 and Lemma 3 on page 5. A model in the form of Equation (2) has a finite list of
exogenous atoms with weights and, for each binary vertex, a kernel
`P(vᵢ | paᵢ, uᵢ)`. The kernel is evaluated at a full assignment and an
exogenous atom. The c*-factor `Q[C ‖ H]` of Equation (3) sums over the atoms
and over the values of `H`, and multiplies the kernels of `C ∪ H`. The sum
over all atoms agrees with the source's sum over `u(C ∪ H)` when the kernels
of `C ∪ H` read only those exogenous variables.

Lemma 3 says that `Q*[C ‖ H] = Q[C ‖ H]` when no selection node points into
`C ∪ H`. The source defines the selection node `Tᵢ → Vᵢ` by a possible change
of `fᵢ` or of `P(Uᵢ)`. `c_star_invariance` takes the absence of those changes
as explicit hypotheses. The kernels of `C ∪ H` are one common function of the
assignment and of the exogenous part they read, in both domains. That
exogenous part has the same distribution in both domains. The step from the drawing
to these hypotheses is not formalized here.
Sources:
https://www.ijcai.org/proceedings/2019/0230.pdf#page=3
https://www.ijcai.org/proceedings/2019/0230.pdf#page=5
-/

namespace OpenCausalScience.Papers.CorreaBareinboim2019.CStarFactor

open Probability.FiniteMass (mass)
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {Ω : Type}

abbrev Assignment (n : Nat) := Fin n → Bool

/-- The assignments that agree with `base` outside `free`, with one entry for
each choice of values on `free`. -/
def completions : List (Fin n) → Assignment n → List (Assignment n)
  | [], base => [base]
  | v :: rest, base => (completions rest base).flatMap fun other =>
      [fun u => if u = v then false else other u, fun u => if u = v then true else other u]

/-- A model in the form of Equation (2). `kernel i v u` is the probability of
the value `v i` given the values of the parents in `v` and the atom `u`. -/
structure Model (n : Nat) (Ω : Type) where
  atoms : List Ω
  weight : Ω → Rat
  kernel : Fin n → Assignment n → Ω → Rat

namespace Model

variable (M : Model n Ω)

/-- Equation (3). The coordinates of `v` outside `C ∪ H` and their parents
are ignored by kernels that read only their own value and parents. -/
def factor (C H : List (Fin n)) (v : Assignment n) : Rat :=
  sumOver M.atoms fun u => M.weight u *
    sumOver (completions H v) fun other => productOver (C ++ H) fun i => M.kernel i other u

/-- Equation (2). -/
def joint (v : Assignment n) : Rat :=
  sumOver M.atoms fun u => M.weight u * productOver (List.finRange n) fun i => M.kernel i v u

/-- `Q[V ‖ ∅] = P(v)`. -/
theorem factor_all_eq_joint (v : Assignment n) :
    M.factor (List.finRange n) [] v = M.joint v := by
  simp only [factor, joint, completions, List.append_nil]
  apply sum_congr
  intro u _
  simp only [sumOver, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]

end Model

private theorem sum_zero {A : Type} (values : List A) : sumOver values (fun _ => (0 : Rat)) = 0 := by
  induction values with
  | nil => rfl
  | cons a rest ih =>
    change 0 + sumOver rest (fun _ => (0 : Rat)) = 0
    rw [ih, Rat.add_zero]

private theorem sum_indicator {K : Type} [DecidableEq K] (picked : K) (F : K → Rat) (c : Rat) :
    ∀ keys : List K, keys.Nodup → picked ∈ keys →
      sumOver keys (fun k => F k * (if picked = k then c else 0)) = F picked * c
  | [], _, member => absurd member List.not_mem_nil
  | k :: rest, unique, member => by
    obtain ⟨absent, restUnique⟩ := List.nodup_cons.mp unique
    change F k * (if picked = k then c else 0) +
      sumOver rest (fun k => F k * (if picked = k then c else 0)) = F picked * c
    by_cases same : picked = k
    · subst same
      have zeros : sumOver rest (fun k => F k * (if picked = k then c else 0)) = 0 := by
        rw [sum_congr rest _ (fun _ => 0) (fun other inside => by
          have different : picked ≠ other := fun equal => absent (equal ▸ inside)
          simp [different, Rat.mul_zero])]
        exact sum_zero rest
      rw [zeros, Rat.add_zero, ite_eq_left rfl]
    · have inside : picked ∈ rest := by
        cases List.mem_cons.mp member with
        | inl equal => exact absurd equal same
        | inr found => exact found
      rw [ite_eq_right same, Rat.mul_zero, Rat.zero_add]
      exact sum_indicator picked F c rest restUnique inside

/-- Group a weighted sum over atoms by the value of `key`. -/
theorem weighted_sum_by_key {K : Type} [DecidableEq K] (atoms : List Ω) (weight : Ω → Rat)
    (key : Ω → K) (keys : List K) (unique : keys.Nodup) (covered : ∀ u ∈ atoms, key u ∈ keys)
    (F : K → Rat) :
    sumOver atoms (fun u => weight u * F (key u)) =
      sumOver keys (fun k => F k * mass atoms weight (fun u => decide (key u = k))) := by
  induction atoms with
  | nil =>
    rw [sum_congr keys _ (fun _ => 0) (fun k _ => by simp [mass, Rat.mul_zero])]
    exact (sum_zero keys).symm
  | cons u rest ih =>
    have restCovered : ∀ v ∈ rest, key v ∈ keys :=
      fun v inside => covered v (List.mem_cons_of_mem u inside)
    have split : ∀ k, F k * mass (u :: rest) weight (fun v => decide (key v = k)) =
        F k * (if key u = k then weight u else 0) +
          F k * mass rest weight (fun v => decide (key v = k)) := by
      intro k
      simp only [mass, List.map_cons, List.sum_cons, decide_eq_true_eq, Rat.mul_add]
    rw [sum_congr keys _ _ (fun k _ => split k), sum_add,
      sum_indicator (key u) F (weight u) keys unique (covered u List.mem_cons_self),
      ← ih restCovered]
    change weight u * F (key u) + sumOver rest (fun v => weight v * F (key v)) = _
    rw [Rat.mul_comm (weight u)]

/-- Lemma 3. The kernels of `C ∪ H` read the exogenous atoms only through
`key` and `key'`, by one function `shared` in both domains, and the two
distributions of the key agree. Then the two c*-factors agree at every
assignment. -/
theorem c_star_invariance {Ω' K : Type} [DecidableEq K] (M : Model n Ω) (M' : Model n Ω')
    (C H : List (Fin n)) (key : Ω → K) (key' : Ω' → K) (shared : Fin n → Assignment n → K → Rat)
    (sourceKernel : ∀ i ∈ C ++ H, ∀ v u, M.kernel i v u = shared i v (key u))
    (targetKernel : ∀ i ∈ C ++ H, ∀ v u, M'.kernel i v u = shared i v (key' u))
    (keys : List K) (unique : keys.Nodup) (sourceKeys : ∀ u ∈ M.atoms, key u ∈ keys)
    (targetKeys : ∀ u ∈ M'.atoms, key' u ∈ keys)
    (sameDistribution : ∀ k ∈ keys, mass M.atoms M.weight (fun u => decide (key u = k)) =
      mass M'.atoms M'.weight (fun u => decide (key' u = k)))
    (v : Assignment n) : M'.factor C H v = M.factor C H v := by
  let F : K → Rat := fun k =>
    sumOver (completions H v) fun other => productOver (C ++ H) fun i => shared i other k
  have source : M.factor C H v = sumOver M.atoms (fun u => M.weight u * F (key u)) := by
    apply sum_congr
    intro u _
    apply congrArg (M.weight u * ·)
    apply sum_congr
    intro other _
    exact product_congr _ _ _ fun i inside => sourceKernel i inside other u
  have target : M'.factor C H v = sumOver M'.atoms (fun u => M'.weight u * F (key' u)) := by
    apply sum_congr
    intro u _
    apply congrArg (M'.weight u * ·)
    apply sum_congr
    intro other _
    exact product_congr _ _ _ fun i inside => targetKernel i inside other u
  rw [source, target, weighted_sum_by_key M.atoms M.weight key keys unique sourceKeys F,
    weighted_sum_by_key M'.atoms M'.weight key' keys unique targetKeys F]
  exact sum_congr keys _ _ fun k inside => by rw [sameDistribution k inside]

end

end OpenCausalScience.Papers.CorreaBareinboim2019.CStarFactor
