module
public import OpenCausalScience.Probability.FiniteSummation

/-! The multiplicative response-pattern reconstruction used with the
full-law criterion of Nabi, Bhattacharya and Shpitser (2020). The
factorization is the reference-pattern parameterization of Sadinle and
Reiter (2017), Theorem 1, DOI 10.1093/biomet/asw063. -/

namespace OpenCausalScience.Papers.NabiEtAl2020.PatternFactorization

open Probability.FiniteSummation

@[expose] public section

variable {P X : Type}

/-- For response patterns the order is proper inclusion of the sets of
missing variables, and rank is the size of the set. -/
structure Patterns (P : Type) where
  rank : P → Nat
  proper : P → List P
  smaller : ∀ {s t}, t ∈ proper s → rank t < rank s

/-- Divide the observed mass by the sum over supported completions
of the product of all proper-subpattern factors. -/
def recover (p : Patterns P) (fiber : P → X → List X) (observed : P → X → Rat)
    (s : P) (x : X) : Rat :=
  observed s x / sumOver (fiber s x) (fun c =>
    productOver (p.proper s).attach (fun t => recover p fiber observed t.val c))
termination_by p.rank s
decreasing_by exact p.smaller t.property

/-- Masked observed masses determine the interaction factors if the true
factor for a pattern is constant across the compatible completions. -/
theorem recover_eq_factor (p : Patterns P) (fiber : P → X → List X)
    (observed factor : P → X → Rat)
    (constant : ∀ s x c, c ∈ fiber s x → factor s c = factor s x)
    (observes : ∀ s x, observed s x =
      sumOver (fiber s x) (fun c => factor s c *
        productOver (p.proper s).attach (fun t => factor t.val c)))
    (support : ∀ s x, sumOver (fiber s x) (fun c =>
      productOver (p.proper s).attach (fun t => factor t.val c)) ≠ 0)
    (s : P) (x : X) : recover p fiber observed s x = factor s x := by
  induction rank : p.rank s using Nat.strongRecOn generalizing s x with
  | ind r ih =>
    rw [recover, observes]
    have subpatterns : ∀ c, productOver (p.proper s).attach
        (fun t => recover p fiber observed t.val c) =
        productOver (p.proper s).attach (fun t => factor t.val c) := by
      intro c
      apply product_congr
      intro t _
      exact ih (p.rank t.val) (rank ▸ p.smaller t.property) t.val c rfl
    simp only [subpatterns]
    rw [sum_congr (fiber s x) _ (fun c => factor s x *
        productOver (p.proper s).attach (fun t => factor t.val c)) (by
      intro c hc
      rw [constant s x c hc]), sum_mul_left]
    exact Rat.mul_div_cancel (support s x)

end
end OpenCausalScience.Papers.NabiEtAl2020.PatternFactorization
