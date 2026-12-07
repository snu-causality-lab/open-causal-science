module
public import OpenCausalScience.Papers.CorreaBareinboim2019.CStarFactor

/-! # The composition step of Transport*

Correa and Bareinboim, IJCAI-19, Equations (19), (22)–(23), Lemma 3 and
Algorithm 2, lines 6–8. Lemma 2 writes the target query as
`Q*[A ‖ H] / ∑_y Q*[A ‖ H]`. Line 7 writes `Q*[A ‖ H]` as a sum over the
values of `W ∩ H` of the factor of the components in `N` times the factors of
the components in `I`. Line 6 takes the first factor from the target margin
`P*(w)` and Lemma 3 takes each factor in `I` from the source domain.

`transport_star_cell` composes these steps. The decomposition of Lemma 1,
the ratio of Lemma 2, the margin of Lemma 4 and the source expressions
returned by Identify* are premises. The equality of the factors in `I` is
derived from `c_star_invariance` under its kernel and exogenous-distribution
hypotheses. `normalized_mixture` performs the division of line 8 when the
factors in `I` form a kernel that sums to one over the outcome, as in the
step from Equation (20) to Equation (25).
Source: https://www.ijcai.org/proceedings/2019/0230.pdf#page=5
-/

namespace OpenCausalScience.Papers.CorreaBareinboim2019.TransportStar

open Probability.FiniteMass (mass)
open Probability.FiniteSummation
open CStarFactor

@[expose] public section

variable {n : Nat} {Ω Ω' Y B K : Type}

/-- Line 8 for a mixture of normalized kernels. With Lean's convention
`q / 0 = 0` no positivity premise is needed. -/
theorem normalized_mixture (outcomes : List Y) (mixing : List B) (weight : B → Rat)
    (kernel : Y → B → Rat) (normalized : ∀ b ∈ mixing, sumOver outcomes (fun y => kernel y b) = 1)
    (y : Y) :
    sumOver mixing (fun b => weight b * kernel y b) /
        sumOver outcomes (fun value => sumOver mixing fun b => weight b * kernel value b) =
      sumOver mixing (fun b => weight b / sumOver mixing weight * kernel y b) := by
  have total : sumOver outcomes (fun value => sumOver mixing fun b => weight b * kernel value b) =
      sumOver mixing weight := by
    rw [sum_swap]
    apply sum_congr
    intro b inside
    rw [sum_mul_left, normalized b inside, Rat.mul_one]
  rw [total, Rat.div_def, ← sum_mul_right]
  apply sum_congr
  intro b _
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm (kernel y b)]

/-- Algorithm 2, lines 6–8, at the cells `cell y b` of the components in `I`.
`components` lists the pairs `(Aᵢ, Hᵢ)` of `I`. Their kernels read the
exogenous atoms through `key` and `key'` by the common function `shared`,
and the key has the same distribution in both domains. -/
theorem transport_star_cell [DecidableEq K] (source : Model n Ω) (target : Model n Ω')
    (outcomes : List Y) (query aFactor : Y → Rat)
    (lemma2 : ∀ y, query y = aFactor y / sumOver outcomes aFactor)
    (mixing : List B) (nFactor : B → Rat) (components : List (List (Fin n) × List (Fin n)))
    (cell : Y → B → Assignment n)
    (decomposition : ∀ y, aFactor y = sumOver mixing fun b =>
      nFactor b * productOver components fun c => target.factor c.1 c.2 (cell y b))
    (margin : B → Rat) (lemma4 : ∀ b ∈ mixing, nFactor b = margin b)
    (key : Ω → K) (key' : Ω' → K) (shared : Fin n → Assignment n → K → Rat)
    (sourceKernel : ∀ c ∈ components, ∀ i ∈ c.1 ++ c.2, ∀ v u,
      source.kernel i v u = shared i v (key u))
    (targetKernel : ∀ c ∈ components, ∀ i ∈ c.1 ++ c.2, ∀ v u,
      target.kernel i v u = shared i v (key' u))
    (keys : List K) (unique : keys.Nodup) (sourceKeys : ∀ u ∈ source.atoms, key u ∈ keys)
    (targetKeys : ∀ u ∈ target.atoms, key' u ∈ keys)
    (sameDistribution : ∀ k ∈ keys, mass source.atoms source.weight (fun u => decide (key u = k)) =
      mass target.atoms target.weight (fun u => decide (key' u = k)))
    (expression : List (Fin n) × List (Fin n) → Assignment n → Rat)
    (identified : ∀ c ∈ components, ∀ value b,
      source.factor c.1 c.2 (cell value b) = expression c (cell value b)) (y : Y) :
    query y =
      (sumOver mixing fun b => margin b * productOver components fun c => expression c (cell y b)) /
        sumOver outcomes fun value => sumOver mixing fun b =>
          margin b * productOver components fun c => expression c (cell value b) := by
  have transported : ∀ value, aFactor value = sumOver mixing fun b =>
      margin b * productOver components fun c => expression c (cell value b) := by
    intro value
    rw [decomposition value]
    apply sum_congr
    intro b inside
    rw [lemma4 b inside]
    apply congrArg (margin b * ·)
    apply product_congr
    intro c member
    rw [c_star_invariance source target c.1 c.2 key key' shared (sourceKernel c member)
      (targetKernel c member) keys unique sourceKeys targetKeys sameDistribution,
      identified c member]
  rw [lemma2 y, transported y]
  exact congrArg _ (sum_congr outcomes _ _ fun value _ => transported value)

end

end OpenCausalScience.Papers.CorreaBareinboim2019.TransportStar
