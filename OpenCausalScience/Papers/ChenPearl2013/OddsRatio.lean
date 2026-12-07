module
public import OpenCausalScience.Probability.ConditionalIndependence

/-! # Odds-ratio collapsibility and recovery from a selected sample

Chen and Pearl (2013), "A simple criterion for controlling selection bias",
AISTATS 2013, PMLR 31:170–177, <https://proceedings.mlr.press/v31/chen13b.html>.

* Definition 1 (p. 171): the `c`-specific odds ratio
  `OR(Y, X | c) = (P(y | x', c) / P(y' | x', c)) / (P(y | x, c) / P(y' | x, c))`.
  Here `x' = y = true` and `x = y' = false`, so it is the cross-product ratio
  of the four cells of `X, Y` in the stratum (`odds_quotient_eq_odds_ratio`).
* Lemma 1 (p. 171, after Didelez et al. 2010): `OR(Y, X | T, U) = OR(Y, X | U)`
  if `X ⊥ T | Y, U` or `Y ⊥ T | X, U` (`odds_ratio_collapsible`).
* Appendix, Theorem 4 (p. 174, from Bareinboim and Pearl 2012): its
  sufficiency direction removes `S`, then `Zₙ`, …, `Z₁` from the
  conditioning set by Lemma 1. `odds_ratio_recursive` is that iteration
  inside nested strata, and `odds_ratio_recoverable` derives the equality
  required by Definition 2 for two distributions that agree on the selected sample.

A stratum is a Boolean event on the atoms of a finite rational distribution. The
independence statements are the shared cross-product ones, so strata of
mass zero are allowed. Each equality of odds ratios assumes that the four
`X, Y` cells of the finest stratum have nonzero mass.
-/

namespace OpenCausalScience.Papers.ChenPearl2013.OddsRatio

open OpenCausalScience.Probability
open FiniteLaw

@[expose] public section

variable {Ω : Type}

/-- Mass of the cell `X = a, Y = b` inside a stratum. -/
def cell (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool) (a b : Bool) : Rat :=
  law.mass (andEvent (andEvent stratum (valueEvent x a)) (valueEvent y b))

/-- Cross-product ratio `P(x', y, c) P(x, y', c) / (P(x', y', c) P(x, y, c))`
with `x' = y = true` and `x = y' = false`. -/
def oddsRatio (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool) : Rat :=
  (cell law x y stratum true true * cell law x y stratum false false) /
    (cell law x y stratum true false * cell law x y stratum false true)

/-- `P(Y = b | X = a, stratum)`. -/
def conditional (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool) (a b : Bool) : Rat :=
  cell law x y stratum a b / law.mass (andEvent stratum (valueEvent x a))

/-- Definition 1 as written: the quotient of the conditional odds of
`y = true` at `x' = true` and at `x = false`. -/
def oddsQuotient (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool) : Rat :=
  (conditional law x y stratum true true / conditional law x y stratum true false) /
    (conditional law x y stratum false true / conditional law x y stratum false false)

private theorem event_eq {e f : Ω → Bool} (h : ∀ ω, e ω = f ω) : e = f := funext h

private theorem cell_le_row (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool)
    (a b : Bool) :
    cell law x y stratum a b ≤ law.mass (andEvent stratum (valueEvent x a)) :=
  law.mass_mono fun _ _ h => (Bool.and_eq_true_iff.mp h).1

private theorem nonzero_of_le {p q : Rat} (zero_le : 0 ≤ p) (le : p ≤ q) (nonzero : p ≠ 0) :
    q ≠ 0 := by
  intro hq
  apply nonzero
  have : p ≤ 0 := hq ▸ le
  exact Rat.le_antisymm this zero_le

/-- Definition 1 is the cross-product ratio when the four cells are nonzero. -/
theorem odds_quotient_eq_odds_ratio (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool)
    (support : ∀ a b, cell law x y stratum a b ≠ 0) :
    oddsQuotient law x y stratum = oddsRatio law x y stratum := by
  have row (a : Bool) : law.mass (andEvent stratum (valueEvent x a)) ≠ 0 :=
    nonzero_of_le (law.mass_nonnegative _) (cell_le_row law x y stratum a true) (support a true)
  have h1 := row true
  have h0 := row false
  have c11 := support true true
  have c10 := support true false
  have c01 := support false true
  have c00 := support false false
  unfold oddsQuotient conditional oddsRatio
  generalize law.mass (andEvent stratum (valueEvent x true)) = m1 at *
  generalize law.mass (andEvent stratum (valueEvent x false)) = m0 at *
  generalize cell law x y stratum true true = q11 at *
  generalize cell law x y stratum true false = q10 at *
  generalize cell law x y stratum false true = q01 at *
  generalize cell law x y stratum false false = q00 at *
  grind

private theorem cell_swap (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool)
    (a b : Bool) : cell law y x stratum b a = cell law x y stratum a b := by
  unfold cell
  congr 1
  funext ω
  simp only [andEvent, Bool.and_assoc, Bool.and_comm (valueEvent y b ω)]

/-- The cross-product ratio is symmetric in the two binary variables. -/
theorem odds_ratio_swap (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool) :
    oddsRatio law y x stratum = oddsRatio law x y stratum := by
  unfold oddsRatio
  rw [cell_swap law x y stratum true true, cell_swap law x y stratum false false,
    cell_swap law x y stratum false true, cell_swap law x y stratum true false,
    Rat.mul_comm (cell law x y stratum false true)]

private theorem mass_and_le_left (law : FiniteLaw Ω) (e f : Ω → Bool) :
    law.mass (andEvent e f) ≤ law.mass e :=
  law.mass_mono fun _ _ h => (Bool.and_eq_true_iff.mp h).1

/-- Lemma 1 inside a stratum, first alternative. If `X ⊥ test | Y` holds
inside `stratum` and the four cells of `stratum ∧ test` are nonzero, then
restricting to `test` leaves the odds ratio unchanged. -/
theorem odds_ratio_restrict_of_left (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum test : Ω → Bool)
    (independent : ∀ b, law.IndependentAt x test (andEvent stratum (valueEvent y b)))
    (support : ∀ a b, cell law x y (andEvent stratum test) a b ≠ 0) :
    oddsRatio law x y (andEvent stratum test) = oddsRatio law x y stratum := by
  -- `q a b`: cells of the restricted stratum; `m a b`: cells of the stratum;
  -- `r b`: mass of `Y = b` in the stratum; `s b`: the same inside `test`.
  have cross (a b : Bool) :
      cell law x y (andEvent stratum test) a b *
          law.mass (andEvent stratum (valueEvent y b)) =
        cell law x y stratum a b * law.mass (andEvent (andEvent stratum (valueEvent y b)) test) := by
    have h := independent b (fun v => decide (v = a)) (fun v => v)
    have e1 : andEvent (andEvent stratum (valueEvent y b))
        (andEvent ((fun v => decide (v = a)) ∘ x) ((fun v => v) ∘ test)) =
          andEvent (andEvent (andEvent stratum test) (valueEvent x a)) (valueEvent y b) :=
      event_eq fun ω => by
        simp only [andEvent, valueEvent, Function.comp_apply]
        cases stratum ω <;> cases test ω <;> cases decide (y ω = b) <;> cases decide (x ω = a) <;> rfl
    have e2 : andEvent (andEvent stratum (valueEvent y b)) ((fun v => decide (v = a)) ∘ x) =
        andEvent (andEvent stratum (valueEvent x a)) (valueEvent y b) :=
      event_eq fun ω => by
        simp only [andEvent, valueEvent, Function.comp_apply]
        cases stratum ω <;> cases decide (y ω = b) <;> cases decide (x ω = a) <;> rfl
    have e3 : andEvent (andEvent stratum (valueEvent y b)) ((fun v => v) ∘ test) =
        andEvent (andEvent stratum (valueEvent y b)) test := rfl
    rw [e1, e2, e3] at h
    exact h
  have fine_le (a b : Bool) :
      cell law x y (andEvent stratum test) a b ≤
        law.mass (andEvent (andEvent stratum (valueEvent y b)) test) :=
    law.mass_mono fun ω _ h => by
      simp only [andEvent, valueEvent, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩
  have fine_le_coarse (a b : Bool) :
      cell law x y (andEvent stratum test) a b ≤ cell law x y stratum a b :=
    law.mass_mono fun ω _ h => by
      simp only [andEvent, valueEvent, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩
  have selected_le (b : Bool) :
      law.mass (andEvent (andEvent stratum (valueEvent y b)) test) ≤
        law.mass (andEvent stratum (valueEvent y b)) :=
    mass_and_le_left law _ _
  have nonneg (a b : Bool) : 0 ≤ cell law x y (andEvent stratum test) a b :=
    law.mass_nonnegative _
  have s1 := nonzero_of_le (nonneg true true) (fine_le true true) (support true true)
  have s0 := nonzero_of_le (nonneg false false) (fine_le false false) (support false false)
  have r1 := nonzero_of_le (law.mass_nonnegative _) (selected_le true) s1
  have r0 := nonzero_of_le (law.mass_nonnegative _) (selected_le false) s0
  have m10 := nonzero_of_le (nonneg true false) (fine_le_coarse true false) (support true false)
  have m01 := nonzero_of_le (nonneg false true) (fine_le_coarse false true) (support false true)
  have q10 := support true false
  have q01 := support false true
  have x11 := cross true true
  have x00 := cross false false
  have x10 := cross true false
  have x01 := cross false true
  unfold oddsRatio
  generalize law.mass (andEvent stratum (valueEvent y true)) = R1 at *
  generalize law.mass (andEvent stratum (valueEvent y false)) = R0 at *
  generalize law.mass (andEvent (andEvent stratum (valueEvent y true)) test) = S1 at *
  generalize law.mass (andEvent (andEvent stratum (valueEvent y false)) test) = S0 at *
  generalize cell law x y (andEvent stratum test) true true = Q11 at *
  generalize cell law x y (andEvent stratum test) false false = Q00 at *
  generalize cell law x y (andEvent stratum test) true false = Q10 at *
  generalize cell law x y (andEvent stratum test) false true = Q01 at *
  generalize cell law x y stratum true true = M11 at *
  generalize cell law x y stratum false false = M00 at *
  generalize cell law x y stratum true false = M10 at *
  generalize cell law x y stratum false true = M01 at *
  grind

/-- Lemma 1 inside a stratum, second alternative: `Y ⊥ test | X`. -/
theorem odds_ratio_restrict_of_right (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum test : Ω → Bool)
    (independent : ∀ a, law.IndependentAt y test (andEvent stratum (valueEvent x a)))
    (support : ∀ a b, cell law x y (andEvent stratum test) a b ≠ 0) :
    oddsRatio law x y (andEvent stratum test) = oddsRatio law x y stratum := by
  rw [← odds_ratio_swap law x y, ← odds_ratio_swap law x y stratum]
  apply odds_ratio_restrict_of_left law y x stratum test independent
  intro b a
  rw [cell_swap law x y]
  exact support a b

/-- One step of the recursive criterion inside a stratum: Lemma 1 applies
to the test in one of its two forms. -/
def Collapsible (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum test : Ω → Bool) : Prop :=
  (∀ b, law.IndependentAt x test (andEvent stratum (valueEvent y b))) ∨
    (∀ a, law.IndependentAt y test (andEvent stratum (valueEvent x a)))

theorem odds_ratio_restrict (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum test : Ω → Bool)
    (step : Collapsible law x y stratum test)
    (support : ∀ a b, cell law x y (andEvent stratum test) a b ≠ 0) :
    oddsRatio law x y (andEvent stratum test) = oddsRatio law x y stratum := by
  rcases step with left | right
  · exact odds_ratio_restrict_of_left law x y stratum test left support
  · exact odds_ratio_restrict_of_right law x y stratum test right support

/-- Lemma 1 for observables. Either `X ⊥ T | Y, U` or `Y ⊥ T | X, U`
gives `OR(Y, X | T = t, U = u) = OR(Y, X | U = u)` whenever the four cells
of the finer stratum are nonzero. -/
theorem odds_ratio_collapsible {T U : Type} [DecidableEq T] [DecidableEq U]
    (law : FiniteLaw Ω) (x y : Ω → Bool) (t : Ω → T) (u : Ω → U)
    (independent : law.IndependentGiven x t (fun ω => (y ω, u ω)) ∨
      law.IndependentGiven y t (fun ω => (x ω, u ω)))
    (t₀ : T) (u₀ : U)
    (support : ∀ a b, cell law x y (andEvent (valueEvent u u₀) (valueEvent t t₀)) a b ≠ 0) :
    oddsRatio law x y (andEvent (valueEvent u u₀) (valueEvent t t₀)) =
      oddsRatio law x y (valueEvent u u₀) := by
  apply odds_ratio_restrict law x y _ _ _ support
  rcases independent with left | right
  · refine Or.inl fun b => ?_
    have h := (left (b, u₀)).map_right (fun v => decide (v = t₀))
    rw [value_event_pair, and_event_comm] at h
    exact h
  · refine Or.inr fun a => ?_
    have h := (right (a, u₀)).map_right (fun v => decide (v = t₀))
    rw [value_event_pair, and_event_comm] at h
    exact h

/-- Restrict a stratum by each test in turn. -/
def restrictAll (stratum : Ω → Bool) : List (Ω → Bool) → (Ω → Bool)
  | [] => stratum
  | test :: rest => restrictAll (andEvent stratum test) rest

/-- Equation 1 of Theorem 4 inside nested strata. Each test collapses
inside the stratum restricted by all earlier tests. In the paper's order the
tests are `Z₁ = z₁, …, Zₙ = zₙ` and finally `S = 1`, and the stratum is
`C = c`. -/
def RecursivelyCollapsible (law : FiniteLaw Ω) (x y : Ω → Bool) :
    (Ω → Bool) → List (Ω → Bool) → Prop
  | _, [] => True
  | stratum, test :: rest =>
    Collapsible law x y stratum test ∧ RecursivelyCollapsible law x y (andEvent stratum test) rest

private theorem restrictAll_sub (stratum : Ω → Bool) (tests : List (Ω → Bool)) (ω : Ω)
    (h : restrictAll stratum tests ω = true) : stratum ω = true := by
  induction tests generalizing stratum with
  | nil => exact h
  | cons test rest ih => exact (Bool.and_eq_true_iff.mp (ih (andEvent stratum test) h)).1

private theorem cell_mono (law : FiniteLaw Ω) (x y : Ω → Bool) {sub stratum : Ω → Bool}
    (h : ∀ ω, sub ω = true → stratum ω = true) (a b : Bool) :
    cell law x y sub a b ≤ cell law x y stratum a b :=
  law.mass_mono fun ω _ hω => by
    simp only [andEvent, Bool.and_eq_true] at hω ⊢
    exact ⟨⟨h ω hω.1.1, hω.1.2⟩, hω.2⟩

/-- The probability content of the sufficiency direction of Theorem 4:
removing the tests one at a time from the end by Lemma 1 returns the odds
ratio of the original stratum. -/
theorem odds_ratio_recursive (law : FiniteLaw Ω) (x y : Ω → Bool) (stratum : Ω → Bool)
    (tests : List (Ω → Bool)) (steps : RecursivelyCollapsible law x y stratum tests)
    (support : ∀ a b, cell law x y (restrictAll stratum tests) a b ≠ 0) :
    oddsRatio law x y (restrictAll stratum tests) = oddsRatio law x y stratum := by
  induction tests generalizing stratum with
  | nil => rfl
  | cons test rest ih =>
    obtain ⟨first, later⟩ := steps
    have inner := ih (andEvent stratum test) later support
    have coarseSupport (a b : Bool) : cell law x y (andEvent stratum test) a b ≠ 0 :=
      nonzero_of_le (law.mass_nonnegative _)
        (cell_mono law x y (restrictAll_sub (andEvent stratum test) rest) a b) (support a b)
    exact inner.trans (odds_ratio_restrict law x y stratum test first coarseSupport)

/-- `P₁(V₋S | S = 1) = P₂(V₋S | S = 1)` for the observed vector, written
without division. -/
def SameSelectedDistribution (law₁ law₂ : FiniteLaw Ω) (selected : Ω → Bool) {V : Type}
    (observed : Ω → V) : Prop :=
  ∀ f : V → Bool, law₁.mass (andEvent selected (f ∘ observed)) * law₂.mass selected =
    law₂.mass (andEvent selected (f ∘ observed)) * law₁.mass selected

/-- An odds ratio in a selected stratum of observed variables is the same
under two distributions that agree on the selected sample. -/
theorem odds_ratio_eq_of_same_selected (law₁ law₂ : FiniteLaw Ω) (selected : Ω → Bool)
    {V : Type} (observed : Ω → V) (same : SameSelectedDistribution law₁ law₂ selected observed)
    (fx fy g : V → Bool) (x y : Ω → Bool) (hx : x = fx ∘ observed) (hy : y = fy ∘ observed)
    (support₁ : law₁.mass selected ≠ 0) (support₂ : law₂.mass selected ≠ 0) :
    oddsRatio law₁ x y (andEvent selected (g ∘ observed)) =
      oddsRatio law₂ x y (andEvent selected (g ∘ observed)) := by
  subst hx hy
  have scaled (law : FiniteLaw Ω) (a b : Bool) :
      cell law (fx ∘ observed) (fy ∘ observed) (andEvent selected (g ∘ observed)) a b =
        law.mass (andEvent selected
          ((fun v => g v && decide (fx v = a) && decide (fy v = b)) ∘ observed)) := by
    unfold cell
    congr 1
    funext ω
    simp only [andEvent, valueEvent, Function.comp_apply, Bool.and_assoc]
  have rel (a b : Bool) := same (fun v => g v && decide (fx v = a) && decide (fy v = b))
  unfold oddsRatio
  rw [scaled law₁, scaled law₁, scaled law₁, scaled law₁,
    scaled law₂, scaled law₂, scaled law₂, scaled law₂]
  have r11 := rel true true
  have r00 := rel false false
  have r10 := rel true false
  have r01 := rel false true
  generalize law₁.mass selected = M1 at *
  generalize law₂.mass selected = M2 at *
  generalize law₁.mass (andEvent selected
    ((fun v => g v && decide (fx v = true) && decide (fy v = true)) ∘ observed)) = A11 at *
  generalize law₁.mass (andEvent selected
    ((fun v => g v && decide (fx v = false) && decide (fy v = false)) ∘ observed)) = A00 at *
  generalize law₁.mass (andEvent selected
    ((fun v => g v && decide (fx v = true) && decide (fy v = false)) ∘ observed)) = A10 at *
  generalize law₁.mass (andEvent selected
    ((fun v => g v && decide (fx v = false) && decide (fy v = true)) ∘ observed)) = A01 at *
  generalize law₂.mass (andEvent selected
    ((fun v => g v && decide (fx v = true) && decide (fy v = true)) ∘ observed)) = B11 at *
  generalize law₂.mass (andEvent selected
    ((fun v => g v && decide (fx v = false) && decide (fy v = false)) ∘ observed)) = B00 at *
  generalize law₂.mass (andEvent selected
    ((fun v => g v && decide (fx v = true) && decide (fy v = false)) ∘ observed)) = B10 at *
  generalize law₂.mass (andEvent selected
    ((fun v => g v && decide (fx v = false) && decide (fy v = true)) ∘ observed)) = B01 at *
  by_cases d1 : A10 * A01 = 0
  · have d2 : B10 * B01 = 0 := by grind
    rw [d1, d2, Rat.div_def, Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.mul_zero]
  · have d2 : B10 * B01 ≠ 0 := by grind
    grind

/-- Definition 2 from the recursive criterion. Suppose each distribution satisfies
the collapsibility steps for `S = 1` placed last, the finest stratum is a
selected event of observed variables, and its cells are nonzero. Then two
distributions that agree on the selected sample have the same odds ratio in the original
stratum. -/
theorem odds_ratio_recoverable (law₁ law₂ : FiniteLaw Ω) (selected : Ω → Bool)
    {V : Type} (observed : Ω → V) (same : SameSelectedDistribution law₁ law₂ selected observed)
    (fx fy g : V → Bool) (x y : Ω → Bool) (hx : x = fx ∘ observed) (hy : y = fy ∘ observed)
    (stratum : Ω → Bool) (tests : List (Ω → Bool))
    (finest : restrictAll stratum (tests ++ [selected]) = andEvent selected (g ∘ observed))
    (steps₁ : RecursivelyCollapsible law₁ x y stratum (tests ++ [selected]))
    (steps₂ : RecursivelyCollapsible law₂ x y stratum (tests ++ [selected]))
    (support₁ : ∀ a b, cell law₁ x y (restrictAll stratum (tests ++ [selected])) a b ≠ 0)
    (support₂ : ∀ a b, cell law₂ x y (restrictAll stratum (tests ++ [selected])) a b ≠ 0) :
    oddsRatio law₁ x y stratum = oddsRatio law₂ x y stratum := by
  have selectedMass (law : FiniteLaw Ω)
      (support : ∀ a b, cell law x y (restrictAll stratum (tests ++ [selected])) a b ≠ 0) :
      law.mass selected ≠ 0 := by
    apply nonzero_of_le (law.mass_nonnegative _) _ (support true true)
    apply law.mass_mono
    intro ω _ h
    simp only [finest, andEvent, Bool.and_eq_true] at h
    exact h.1.1.1
  rw [← odds_ratio_recursive law₁ x y stratum _ steps₁ support₁,
    ← odds_ratio_recursive law₂ x y stratum _ steps₂ support₂, finest]
  exact odds_ratio_eq_of_same_selected law₁ law₂ selected observed same fx fy g x y hx hy
    (selectedMass law₁ support₁) (selectedMass law₂ support₂)

end

end OpenCausalScience.Papers.ChenPearl2013.OddsRatio
