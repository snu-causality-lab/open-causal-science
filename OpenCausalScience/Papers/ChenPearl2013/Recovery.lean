module
public import OpenCausalScience.Papers.ChenPearl2013.OddsRatio
public import OpenCausalScience.Papers.ChenPearl2013.Figures

/-! # Recovery of the odds ratio from Equation 1

Chen and Pearl (2013), "A simple criterion for controlling selection bias",
AISTATS 2013, PMLR 31:170–177, <https://proceedings.mlr.press/v31/chen13b.html>.

Appendix, Theorem 4 (p. 174), quoted from Bareinboim and Pearl (2012): if an
ordered set `Z = (Z₁, …, Zₙ)` of observed variables satisfies Equation 1,
then `OR(Y, X | C) = OR(Y, X | C, Z, S = 1)`, so the odds ratio is
`G`-recoverable in the sense of Definition 2 (p. 171). The paper's proof of
Theorem 2 uses this direction of Theorem 4.

Every variable is binary here, and an outcome is `ω : Fin n → Bool`. The
graph enters through one explicit hypothesis, `VertexMarkov`: whenever two
vertices are d-separated by a list of vertices, their coordinates are
independent given the listed coordinates. Distributions that factorize along
`G` have this property (the global Markov property of Lauritzen et al. 1990),
but that implication is not proved in this repository and is assumed for both
distributions. The odds ratio needs its four cells in the finest stratum
`C = c, Z = z, S = 1` to be nonzero.

`figure2_recoverable` and `figure7_recoverable` apply the theorem to the
orderings `(W)` of Figure 2 and `(W₁, W₂, W₄)` of Figure 7(a).
-/

namespace OpenCausalScience.Papers.ChenPearl2013.Recovery

open OpenCausalScience
open OpenCausalScience.Probability
open FiniteLaw
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.JungEtAl2024.StageGraph (DSeparatedBy)
open OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery (dSeparated_true_iff_dSeparatedBy)
open OpenCausalScience.Papers.ChenPearl2013.OddsRatio
open OpenCausalScience.Papers.ChenPearl2013.Criterion

@[expose] public section

variable {n : Nat}

/-- The coordinate of a vertex. -/
def coord (v : Fin n) : (Fin n → Bool) → Bool := fun ω => ω v

/-- The coordinates of the listed vertices. -/
def values (L : List (Fin n)) : (Fin n → Bool) → List Bool := fun ω => L.map ω

/-- The coordinates of the listed vertices, with every other coordinate set to `false`. -/
def restrictTo (L : List (Fin n)) : (Fin n → Bool) → (Fin n → Bool) :=
  fun ω v => if L.contains v then ω v else false

/-- The global Markov property for pairs of vertices. -/
def VertexMarkov (G : DAG n) (law : FiniteLaw (Fin n → Bool)) : Prop :=
  ∀ a b (L : List (Fin n)), DSeparatedBy (Conditioning.ofPredicate G L.contains) a b →
    law.IndependentGiven (coord a) (coord b) (values L)

/-- The listed vertices take the values given by `z`. -/
def agreeOn (L : List (Fin n)) (z : Fin n → Bool) : (Fin n → Bool) → Bool :=
  fun ω => L.all fun v => decide (ω v = z v)

/-- The tests `V = z(V)` for the listed vertices, in order. -/
def tests (L : List (Fin n)) (z : Fin n → Bool) : List ((Fin n → Bool) → Bool) :=
  L.map fun v => valueEvent (coord v) (z v)

theorem restrictAll_append {Ω : Type} (stratum : Ω → Bool) (first second : List (Ω → Bool)) :
    restrictAll stratum (first ++ second) = restrictAll (restrictAll stratum first) second := by
  induction first generalizing stratum with
  | nil => rfl
  | cons test rest ih => exact ih (andEvent stratum test)

theorem restrictAll_tests (stratum : (Fin n → Bool) → Bool) (L : List (Fin n)) (z : Fin n → Bool)
    (ω : Fin n → Bool) : restrictAll stratum (tests L z) ω = (stratum ω && agreeOn L z ω) := by
  induction L generalizing stratum with
  | nil => simp [restrictAll, tests, agreeOn]
  | cons v rest ih =>
    change restrictAll (andEvent stratum (valueEvent (coord v) (z v))) (tests rest z) ω = _
    rw [ih]
    simp only [andEvent, valueEvent, coord, agreeOn, List.all_cons, Bool.and_assoc]
    rfl

private theorem decide_map_eq (L : List (Fin n)) (ω z : Fin n → Bool) :
    decide (L.map ω = L.map z) = agreeOn L z ω := by
  induction L with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, List.cons.injEq, agreeOn, List.all_cons] at ih ⊢
    rw [← ih]
    by_cases hv : ω v = z v <;> simp [hv]

private theorem conditioning_event (a : Fin n) (L : List (Fin n)) (z : Fin n → Bool) (b : Bool) :
    valueEvent (values (a :: L)) (b :: L.map z) = andEvent (agreeOn L z) (valueEvent (coord a) b) := by
  funext ω
  simp only [valueEvent, values, List.map_cons, List.cons.injEq, andEvent, coord]
  rw [← decide_map_eq]
  by_cases ha : ω a = b <;> by_cases hL : L.map ω = L.map z <;> simp [ha, hL]

private theorem stratum_eq (C E : List (Fin n)) (z : Fin n → Bool) :
    restrictAll (agreeOn C z) (tests E z) = agreeOn (C ++ E) z := by
  funext ω
  rw [restrictAll_tests]
  simp only [agreeOn, List.all_append]

private theorem collapsible_of_separation (G : DAG n) (law : FiniteLaw (Fin n → Bool))
    (markov : VertexMarkov G law) (x y t : Fin n) (C E : List (Fin n)) (z : Fin n → Bool)
    (separated :
      DSeparatedBy (Conditioning.ofPredicate G (y :: C ++ E).contains) x t ∨
        DSeparatedBy (Conditioning.ofPredicate G (x :: C ++ E).contains) y t) :
    Collapsible law (coord x) (coord y) (restrictAll (agreeOn C z) (tests E z))
      (valueEvent (coord t) (z t)) := by
  rw [stratum_eq]
  rcases separated with left | right
  · refine Or.inl fun b => ?_
    have h := (markov x t _ left (b :: (C ++ E).map z)).map_right (fun v => decide (v = z t))
    rw [List.cons_append, conditioning_event] at h
    exact h
  · refine Or.inr fun a => ?_
    have h := (markov y t _ right (a :: (C ++ E).map z)).map_right (fun v => decide (v = z t))
    rw [List.cons_append, conditioning_event] at h
    exact h

/-- Equation 1 gives the collapsibility steps of `RecursivelyCollapsible`
for the tests `Zᵢ = zᵢ` that follow the already placed `earlier`. -/
theorem recursively_collapsible_of_equation_one_from (G : DAG n)
    (law : FiniteLaw (Fin n → Bool)) (markov : VertexMarkov G law) (x y : Fin n)
    (C : List (Fin n)) (z : Fin n → Bool) :
    ∀ earlier rest, EquationOneFrom G x y C earlier rest →
      RecursivelyCollapsible law (coord x) (coord y) (restrictAll (agreeOn C z) (tests earlier z))
        (tests rest z) := by
  intro earlier rest
  induction rest generalizing earlier with
  | nil => intro _; trivial
  | cons t rest ih =>
    rintro ⟨step, later⟩
    refine ⟨collapsible_of_separation G law markov x y t C earlier z step, ?_⟩
    have next := ih (earlier ++ [t]) later
    rw [tests, List.map_append, restrictAll_append] at next
    exact next

/-- Equation 1 with `Z^S = (Z₁, …, Zₙ, S)` gives the collapsibility steps for
`Z₁ = z₁, …, Zₙ = zₙ, S = z(S)` inside `C = c`. -/
theorem recursively_collapsible_of_equation_one (G : DAG n) (law : FiniteLaw (Fin n → Bool))
    (markov : VertexMarkov G law) (x y s : Fin n) (C order : List (Fin n)) (z : Fin n → Bool)
    (equation : EquationOne G x y s C order) :
    RecursivelyCollapsible law (coord x) (coord y) (agreeOn C z) (tests (order ++ [s]) z) :=
  recursively_collapsible_of_equation_one_from G law markov x y C z [] (order ++ [s]) equation

/-- The "Moreover" clause of Theorem 4: `OR(Y, X | C = c) = OR(Y, X | C = c, Z = z, S = 1)`. -/
theorem odds_ratio_selected_eq (G : DAG n) (law : FiniteLaw (Fin n → Bool))
    (markov : VertexMarkov G law) (x y s : Fin n) (C order : List (Fin n)) (z : Fin n → Bool)
    (equation : EquationOne G x y s C order)
    (support : ∀ a b, cell law (coord x) (coord y) (restrictAll (agreeOn C z) (tests (order ++ [s]) z))
      a b ≠ 0) :
    oddsRatio law (coord x) (coord y) (restrictAll (agreeOn C z) (tests (order ++ [s]) z)) =
      oddsRatio law (coord x) (coord y) (agreeOn C z) :=
  odds_ratio_recursive law _ _ _ _
    (recursively_collapsible_of_equation_one G law markov x y s C order z equation) support

/-- The sufficiency direction of Theorem 4 for Definition 2. Two
distributions with the vertex Markov property for `G` that agree on the
selected distribution of the `observed` coordinates have the same
`OR(Y, X | C = c)`, provided an ordered set of observed variables satisfies
Equation 1 and the finest cells are nonzero. -/
theorem odds_ratio_recoverable_of_equation_one (G : DAG n) (law₁ law₂ : FiniteLaw (Fin n → Bool))
    (markov₁ : VertexMarkov G law₁) (markov₂ : VertexMarkov G law₂)
    (x y s : Fin n) (C order observed : List (Fin n))
    (equation : EquationOne G x y s C order)
    (xObserved : x ∈ observed) (yObserved : y ∈ observed)
    (covered : ∀ v ∈ C ++ order, v ∈ observed)
    (same : SameSelectedDistribution law₁ law₂ (valueEvent (coord s) true) (restrictTo observed))
    (z : Fin n → Bool) (selected : z s = true)
    (support₁ : ∀ a b, cell law₁ (coord x) (coord y)
      (restrictAll (agreeOn C z) (tests (order ++ [s]) z)) a b ≠ 0)
    (support₂ : ∀ a b, cell law₂ (coord x) (coord y)
      (restrictAll (agreeOn C z) (tests (order ++ [s]) z)) a b ≠ 0) :
    oddsRatio law₁ (coord x) (coord y) (agreeOn C z) =
      oddsRatio law₂ (coord x) (coord y) (agreeOn C z) := by
  have split : tests (order ++ [s]) z = tests order z ++ [valueEvent (coord s) true] := by
    simp only [tests, List.map_append, List.map_cons, List.map_nil, selected]
  have keep (v : Fin n) (member : v ∈ observed) (ω : Fin n → Bool) : restrictTo observed ω v = ω v := by
    simp [restrictTo, member]
  have hx : coord x = (fun w => w x) ∘ restrictTo observed :=
    funext fun ω => (keep x xObserved ω).symm
  have hy : coord y = (fun w => w y) ∘ restrictTo observed :=
    funext fun ω => (keep y yObserved ω).symm
  have finest : restrictAll (agreeOn C z) (tests order z ++ [valueEvent (coord s) true]) =
      andEvent (valueEvent (coord s) true) (agreeOn (C ++ order) z ∘ restrictTo observed) := by
    funext ω
    have inner : agreeOn (C ++ order) z (restrictTo observed ω) = agreeOn (C ++ order) z ω := by
      apply Bool.eq_iff_iff.mpr
      simp only [agreeOn, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h v member
        rw [← keep v (covered v member) ω]
        exact h v member
      · intro h v member
        rw [keep v (covered v member) ω]
        exact h v member
    rw [← split, restrictAll_tests]
    show (agreeOn C z ω && agreeOn (order ++ [s]) z ω) =
      (valueEvent (coord s) true ω && agreeOn (C ++ order) z (restrictTo observed ω))
    rw [inner]
    simp only [agreeOn, List.all_append, List.all_cons, List.all_nil, Bool.and_true, valueEvent,
      coord, selected]
    generalize (C.all fun v => decide (ω v = z v)) = a
    generalize (order.all fun v => decide (ω v = z v)) = b
    cases a <;> cases b <;> simp <;> exact Bool.eq_iff_iff.mpr decide_eq_true_iff.symm
  rw [split] at support₁ support₂
  exact odds_ratio_recoverable law₁ law₂ (valueEvent (coord s) true) (restrictTo observed) same
    (fun w => w x) (fun w => w y) (agreeOn (C ++ order) z) (coord x) (coord y) hx hy
    (agreeOn C z) (tests order z) finest
    (split ▸ recursively_collapsible_of_equation_one G law₁ markov₁ x y s C order z equation)
    (split ▸ recursively_collapsible_of_equation_one G law₂ markov₂ x y s C order z equation)
    support₁ support₂

/-- Figure 2: the ordering `(W)` satisfies Equation 1, so `OR(Y, X)` is
recovered from the selected distribution of `X, Y, W`. -/
theorem figure2_recoverable (law₁ law₂ : FiniteLaw (Fin 4 → Bool))
    (markov₁ : VertexMarkov Figures.Figure2.graph law₁)
    (markov₂ : VertexMarkov Figures.Figure2.graph law₂)
    (same : SameSelectedDistribution law₁ law₂ (valueEvent (coord Figures.Figure2.s) true)
      (restrictTo [Figures.Figure2.x, Figures.Figure2.y, Figures.Figure2.w]))
    (z : Fin 4 → Bool) (selected : z Figures.Figure2.s = true)
    (support₁ : ∀ a b, cell law₁ (coord Figures.Figure2.x) (coord Figures.Figure2.y)
      (restrictAll (agreeOn [] z) (tests [Figures.Figure2.w, Figures.Figure2.s] z)) a b ≠ 0)
    (support₂ : ∀ a b, cell law₂ (coord Figures.Figure2.x) (coord Figures.Figure2.y)
      (restrictAll (agreeOn [] z) (tests [Figures.Figure2.w, Figures.Figure2.s] z)) a b ≠ 0) :
    oddsRatio law₁ (coord Figures.Figure2.x) (coord Figures.Figure2.y) (agreeOn [] z) =
      oddsRatio law₂ (coord Figures.Figure2.x) (coord Figures.Figure2.y) (agreeOn [] z) :=
  odds_ratio_recoverable_of_equation_one _ law₁ law₂ markov₁ markov₂ _ _ _ [] [Figures.Figure2.w] _
    ((equationOne_iff _ _ _ _ _ _).mp (by decide)) (by decide) (by decide) (by decide) same z selected
    support₁ support₂

/-- Figure 7(a): the ordering `(W₁, W₂, W₄)` satisfies Equation 1, so
`OR(Y, X)` is recovered from the selected distribution of `X, Y, W₁, …, W₄`. -/
theorem figure7_recoverable (law₁ law₂ : FiniteLaw (Fin 7 → Bool))
    (markov₁ : VertexMarkov Figures.Figure7.graph law₁)
    (markov₂ : VertexMarkov Figures.Figure7.graph law₂)
    (same : SameSelectedDistribution law₁ law₂ (valueEvent (coord Figures.Figure7.s) true)
      (restrictTo [Figures.Figure7.x, Figures.Figure7.y, Figures.Figure7.w1, Figures.Figure7.w2,
        Figures.Figure7.w3, Figures.Figure7.w4]))
    (z : Fin 7 → Bool) (selected : z Figures.Figure7.s = true)
    (support₁ : ∀ a b, cell law₁ (coord Figures.Figure7.x) (coord Figures.Figure7.y)
      (restrictAll (agreeOn [] z)
        (tests [Figures.Figure7.w1, Figures.Figure7.w2, Figures.Figure7.w4, Figures.Figure7.s] z))
      a b ≠ 0)
    (support₂ : ∀ a b, cell law₂ (coord Figures.Figure7.x) (coord Figures.Figure7.y)
      (restrictAll (agreeOn [] z)
        (tests [Figures.Figure7.w1, Figures.Figure7.w2, Figures.Figure7.w4, Figures.Figure7.s] z))
      a b ≠ 0) :
    oddsRatio law₁ (coord Figures.Figure7.x) (coord Figures.Figure7.y) (agreeOn [] z) =
      oddsRatio law₂ (coord Figures.Figure7.x) (coord Figures.Figure7.y) (agreeOn [] z) :=
  odds_ratio_recoverable_of_equation_one _ law₁ law₂ markov₁ markov₂ _ _ _ []
    [Figures.Figure7.w1, Figures.Figure7.w2, Figures.Figure7.w4] _
    ((equationOne_iff _ _ _ _ _ _).mp (by decide +kernel)) (by decide) (by decide) (by decide) same z
    selected support₁ support₂

end

end OpenCausalScience.Papers.ChenPearl2013.Recovery
