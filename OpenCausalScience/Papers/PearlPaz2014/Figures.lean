module
public import OpenCausalScience.Papers.PearlPaz2014.Graphical

/-! # The examples of Pearl and Paz (2014)

Pearl and Paz, "Confounding equivalence in causal inference",
J. Causal Inference 2(1):75–93 (2014), <https://doi.org/10.1515/jci-2013-0020>,
checked against UCLA Technical Report R-343w (October 2013): Figure 1 and the
discussion on pp. 6 and 14, and Figure 2 with Section 4 (pp. 8–9).

Figure 1:
* `T = {V₁, W₁}` and `Z = {V₂, W₂}` satisfy (i) and (ii) of Theorem 1.
* `T = {V₁, W₂}` and `Z = {V₂, W₁}` both satisfy the back-door criterion, and
  neither `C*` nor `C**` of Corollary 1 holds (text, p. 6).
* The caption's pair `T = {V₁, W₂}`, `Z = {V₂, W₂}` satisfies the back-door
  criterion, and, contrary to the caption, it also satisfies (i) and (ii) of
  Theorem 1 with these roles.
* `{W₁} ∼ {W₁, W₂}` by `C*`, while `{W₂}` versus `{W₁, W₂}` and `{W₁}` versus
  `{W₂}` fail the test of Theorem 2.
* The partition `T = {V₁, W₂}`, `S₁ = {V₂}`, `S₂ = {W₁}` meets (i′) and (ii′)
  of Theorem 4.

Figure 2:
* No subset of `{W₁, W₂, W₃}` satisfies the back-door criterion.
* The removal procedure returns the Markov boundaries stated in Section 4; for
  every subset of the six covariates its result is a blanket contained in every
  blanket among the subsets.
* The equivalences of Section 4 and the stepwise chain from `{W₁, W₂, V₁}` to
  `{V₂, W₃}` pass the test of Theorem 2.
* The boundary of `{W₃}` is `∅`, as the caption says; the text's later
  `Z_m = {W₃}` for `Z = {W₃}` does not match it.
* Lemma 3 (`Z_m = T_m` iff `(X ⊥ (Z ∪ T) | Z ∩ T)_G`) holds for every pair of
  subsets of `{W₁, W₂, W₃, W₄}`.
-/

namespace OpenCausalScience.Papers.PearlPaz2014.Figures

open OpenCausalScience
open OpenCausalScience.Probability
open OpenCausalScience.Papers.PearlPaz2014.Adjustment
open OpenCausalScience.Papers.PearlPaz2014.Graphical

@[expose] public section

/-- All sublists of a list. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (subsets l).map (a :: ·) ++ subsets l

/-- A DAG from a list of arrows that increase in the vertex order. -/
def ofEdges {n : Nat} (arrows : List (Fin n × Fin n))
    (increasing : ∀ u v, arrows.contains (u, v) = true → u.val < v.val) : DAG n where
  edge u v := arrows.contains (u, v)
  rank v := v.val
  edge_increases := increasing

/-! ## Figure 1 -/

namespace Figure1

def w1 : Fin 6 := 0
def v1 : Fin 6 := 1
def w2 : Fin 6 := 2
def v2 : Fin 6 := 3
def x : Fin 6 := 4
def y : Fin 6 := 5

def graph : DAG 6 :=
  ofEdges [(w1, w2), (w1, x), (w2, y), (v1, v2), (v1, x), (v2, y), (x, y)] (by decide)

/-- (i) `(X ⊥ Z | T)` and (ii) `(Y ⊥ T | X, Z)` for `T = {V₁, W₁}`, `Z = {V₂, W₂}`. -/
theorem theorem_one_pair :
    SeparatedFromList graph x [v2, w2] [v1, w1] ∧ SeparatedFromList graph y [v1, w1] [x, v2, w2] := by
  rw [← separatedFromList_iff, ← separatedFromList_iff]
  decide

/-- `T = {V₁, W₂}` and `Z = {V₂, W₁}` satisfy the back-door criterion, and
neither `C*` nor `C**` holds. -/
theorem admissible_pair_outside_corollary :
    BackDoor graph x y [v1, w2] ∧ BackDoor graph x y [v2, w1] ∧
      ¬ (SeparatedFromList graph x [v2, w1] [v1, w2] ∧
        SeparatedFromList graph y [v1, w2] [v2, w1, x]) ∧
      ¬ (SeparatedFromList graph x [v1, w2] [v2, w1] ∧
        SeparatedFromList graph y [v2, w1] [v1, w2, x]) := by
  simp only [← backDoor_iff, ← separatedFromList_iff]
  decide

/-- The caption's pair `T = {V₁, W₂}`, `Z = {V₂, W₂}`: both satisfy the
back-door criterion, and (i) and (ii) of Theorem 1 hold for them. -/
theorem caption_pair :
    BackDoor graph x y [v1, w2] ∧ BackDoor graph x y [v2, w2] ∧
      SeparatedFromList graph x [v2, w2] [v1, w2] ∧
      SeparatedFromList graph y [v1, w2] [x, v2, w2] := by
  simp only [← backDoor_iff, ← separatedFromList_iff]
  decide

/-- `{W₁}` and `{W₁, W₂}` fail the back-door criterion, yet `C*` holds. -/
theorem w1_subset_pair :
    ¬ BackDoor graph x y [w1] ∧ ¬ BackDoor graph x y [w1, w2] ∧
      SeparatedFromList graph x [w1, w2] [w1] ∧ SeparatedFromList graph y [w1] [x, w1, w2] := by
  simp only [← backDoor_iff, ← separatedFromList_iff]
  decide

/-- `{W₁}` and `{W₁, W₂}` are c-equivalent in every distribution with the Markov
property for Figure 1 and positive `P(x, w₁)` on the strata of `W₁`. -/
theorem w1_c_equivalent {V : Type} [DecidableEq V] (law : FiniteLaw (Fin 6 → V))
    (markov : Markov graph law) (overlap : Overlap law (coord x) (values [w1])) :
    CEquivalent law (coord x) (coord y) (values [w1]) (values [w1, w2]) :=
  c_equivalent_of_separated graph law markov x y [w1] [] [w2]
    ((separatedFromList_iff _ _ _ _).mp (by decide)) overlap

/-- `{W₁, W₂}` versus `{W₂}`, and `{W₁}` versus `{W₂}`, fail the test of
Theorem 2; `{W₁}` versus `{W₂}` fails (ii) of Theorem 1 while meeting (i). -/
theorem failing_pairs :
    cEquivalenceTest graph x y [w1, w2] [w2] = false ∧
      cEquivalenceTest graph x y [w1] [w2] = false ∧
      SeparatedFromList graph x [w2] [w1] ∧ ¬ SeparatedFromList graph y [w1] [x, w2] := by
  simp only [← separatedFromList_iff]
  decide

/-- Theorem 4's example: `T = {V₁, W₂}`, `S₁ = {V₂}`, `S₂ = {W₁}` satisfy
(i′) `S₁ ⊥ X | T` and (ii′) `S₂ ⊥ Y | S₁, X, T`. -/
theorem set_subset_example :
    SeparatedFromList graph x [v2] [v1, w2] ∧ SeparatedFromList graph y [w1] [v2, x, v1, w2] := by
  rw [← separatedFromList_iff, ← separatedFromList_iff]
  decide

end Figure1

/-! ## Figure 2 -/

namespace Figure2

def w1 : Fin 9 := 0
def w4 : Fin 9 := 1
def w5 : Fin 9 := 2
def v1 : Fin 9 := 3
def w2 : Fin 9 := 4
def w3 : Fin 9 := 5
def v2 : Fin 9 := 6
def x : Fin 9 := 7
def y : Fin 9 := 8

def graph : DAG 9 :=
  ofEdges [(w1, w2), (w1, x), (w4, w2), (w4, w3), (w5, w3), (w5, y), (v1, v2), (v1, x),
    (v2, y), (x, y)] (by decide)

/-- No subset of `{W₁, W₂, W₃}` satisfies the back-door criterion. -/
theorem no_admissible_subset : ∀ S ∈ subsets [w1, w2, w3], ¬ BackDoor graph x y S := by
  intro S member
  rw [← backDoor_iff]
  revert S member
  decide

/-- The Markov boundaries named in Section 4 and in the caption. -/
theorem boundaries :
    markovBoundary graph x [w1, w2] = [w1] ∧ markovBoundary graph x [w1, w3] = [w1] ∧
      markovBoundary graph x [w4] = [] ∧ markovBoundary graph x [w3] = [] ∧
      markovBoundary graph x [w2] = [w2] ∧ markovBoundary graph x [w1, w2, v1] = [w1, v1] ∧
      markovBoundary graph x [v2, w3] = [v2] := by
  decide

/-- For every subset `S` of the six covariates, the removal procedure returns a
blanket of `S` that is contained in every blanket of `S`. -/
theorem boundary_least :
    ∀ S ∈ subsets [w1, w2, w3, w4, v1, v2],
      IsBlanket graph x S (markovBoundary graph x S) ∧
        ∀ S' ∈ subsets S, IsBlanket graph x S S' → ∀ v ∈ markovBoundary graph x S, v ∈ S' := by
  have checked : ∀ S ∈ subsets [w1, w2, w3, w4, v1, v2],
      isBlanket graph x S (markovBoundary graph x S) = true ∧
        ∀ S' ∈ subsets S, isBlanket graph x S S' = true → ∀ v ∈ markovBoundary graph x S, v ∈ S' := by
    decide +kernel
  intro S member
  obtain ⟨blanket, least⟩ := checked S member
  exact ⟨(isBlanket_iff _ _ _ _).mp blanket,
    fun S' sub other => least S' sub ((isBlanket_iff _ _ _ _).mpr other)⟩

/-- The equivalences and non-equivalences stated for Figure 2. -/
theorem section_four_pairs :
    cEquivalenceTest graph x y [w1, w2] [w1, w3] = true ∧
      cEquivalenceTest graph x y [w1] [w2] = false ∧
      cEquivalenceTest graph x y [w4] [w3] = true ∧
      cEquivalenceTest graph x y [w2] [w3] = false := by
  decide

/-- The stepwise chain `{W₁, W₂, V₁} ∼ {W₁, V₁} ∼ {V₁} ∼ {V₁, V₂} ∼ {V₂} ∼ {V₂, W₃}`
of Section 4: the first and last steps meet condition 1, and the four middle
sets `T_m = {W₁, V₁}`, `{V₁}`, `{V₁, V₂}`, `Z_m = {V₂}` satisfy the back-door
criterion. -/
theorem stepwise_chain :
    conditionOne graph x [w1, w2, v1] [w1, v1] = true ∧
      BackDoor graph x y [w1, v1] ∧ BackDoor graph x y [v1] ∧ BackDoor graph x y [v1, v2] ∧
      BackDoor graph x y [v2] ∧ conditionOne graph x [v2] [v2, w3] = true := by
  simp only [← backDoor_iff]
  decide

/-- Toward `Z = {W₃}` the chain stops at `{V₁}`: neither `∅` nor `{W₃}` passes
the test with `{V₁}`, and the boundary of `{W₃}` is `∅`, not `{W₃}`. -/
theorem no_step_to_w3 :
    cEquivalenceTest graph x y [v1] [] = false ∧ cEquivalenceTest graph x y [v1] [w3] = false ∧
      cEquivalenceTest graph x y [w1, w2, v1] [w3] = false ∧ markovBoundary graph x [w3] = [] := by
  decide

/-- Lemma 3 on Figure 2: for subsets `Z, T` of `{W₁, W₂, W₃, W₄}`, the removal
procedure gives the same boundary exactly when `(X ⊥ (Z ∪ T) | Z ∩ T)_G`. -/
theorem lemma_three_check :
    ∀ Z ∈ subsets [w1, w2, w3, w4], ∀ T ∈ subsets [w1, w2, w3, w4],
      ((∀ v, v ∈ markovBoundary graph x Z ↔ v ∈ markovBoundary graph x T) ↔
        SeparatedFromList graph x (Z ++ T) (Z.filter T.contains)) := by
  have checked : ∀ Z ∈ subsets [w1, w2, w3, w4], ∀ T ∈ subsets [w1, w2, w3, w4],
      ((∀ v, v ∈ markovBoundary graph x Z ↔ v ∈ markovBoundary graph x T) ↔
        separatedFromList graph x (Z ++ T) (Z.filter T.contains) = true) := by
    decide +kernel
  intro Z hZ T hT
  rw [← separatedFromList_iff]
  exact checked Z hZ T hT

/-- `{W₁, W₂}` and `{W₁, W₃}` are c-equivalent in every distribution with the
Markov property for Figure 2 and positive `P(x, w₁)` on the strata of `W₁`. -/
theorem w1w2_c_equivalent {V : Type} [DecidableEq V] (law : FiniteLaw (Fin 9 → V))
    (markov : Markov graph law) (overlap : Overlap law (coord x) (values [w1])) :
    CEquivalent law (coord x) (coord y) (values [w1, w2]) (values [w1, w3]) :=
  c_equivalent_of_separated graph law markov x y [w1] [w2] [w3]
    ((separatedFromList_iff _ _ _ _).mp (by decide)) overlap

end Figure2

end

end OpenCausalScience.Papers.PearlPaz2014.Figures
