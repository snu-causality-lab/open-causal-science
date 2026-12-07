module
public import OpenCausalScience.Papers.ChenPearl2013.Criterion

/-! # The examples of Chen and Pearl (2013)

Chen and Pearl (2013), "A simple criterion for controlling selection bias",
AISTATS 2013, PMLR 31:170–177, <https://proceedings.mlr.press/v31/chen13b.html>.

Figures 1–9 (pp. 170–174) with `C = ∅`. The candidates for `Z` are the
observed covariates other than `X`, `Y` and `S`; the latent `U` of
Figures 8(a) and 9(a) is not a candidate. Each figure is a DAG on `Fin n`,
numbered so that arrows increase.

* Figures 3, 4 and 5 contain resilient paths of Types 1, 2 and 3; no
  ordered subset of the candidates satisfies Equation 1 of Theorem 4.
* Figures 1, 2, 7(a), 8(a) and 9(a) contain no resilient path. Their
  drainage graphs are Figures 6, 7(b), 8(b) and 9(b) (empty for Figure 1).
  The candidate sets passing the test of Theorem 2 are exactly those listed
  in the text, and they are exactly the sets with an ordering that satisfies
  Equation 1.
* Figure 9(c) contains the Type 2 resilient path `X → Y ← W₃ → W₂ → S`
  built from its straight arrows. The figure also draws two crossing arcs;
  read as `W₁ → Y` and `W₃ → X`, they make `W₁` and `W₃` resilient, as the
  text states, and add both arcs to the drainage graph.
* In Figure 2, `(X ⊥ W | Y)_G` holds and `(X ⊥ W | Y, S)_G` fails.
-/

namespace OpenCausalScience.Papers.ChenPearl2013.Figures

open OpenCausalScience
open OpenCausalScience.Papers.ChenPearl2013.Criterion
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.JungEtAl2024.StageGraph (DSeparatedBy)
open OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery (dSeparated_true_iff_dSeparatedBy)

@[expose] public section

/-- All sublists of a list. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (subsets l).map (a :: ·) ++ subsets l

/-- The lists obtained by inserting `a` at each position. -/
def insertions {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertions a l).map (b :: ·)

/-- All orderings of a list. -/
def orderings {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (orderings l).flatMap (insertions a)

/-- A DAG from a list of arrows that increase in the vertex order. -/
def ofEdges {n : Nat} (arrows : List (Fin n × Fin n))
    (increasing : ∀ u v, arrows.contains (u, v) = true → u.val < v.val) : DAG n where
  edge u v := arrows.contains (u, v)
  rank v := v.val
  edge_increases := increasing

/-- `Z` ranges over the sublists of `candidates`. The sets passing the test of
Theorem 2 are `accepted`, and so are the sets with an ordering satisfying
Equation 1. -/
def Agreement {n : Nat} (G : DAG n) (x y s : Fin n) (candidates : List (Fin n))
    (accepted : List (List (Fin n))) : Prop :=
  (∀ Z ∈ subsets candidates, ChenPearlTest G x y s [] candidates.contains Z ↔ Z ∈ accepted) ∧
    (∀ Z ∈ subsets candidates, (∃ order ∈ orderings Z, EquationOne G x y s [] order) ↔
      Z ∈ accepted)

private theorem agreement_of_bool {n : Nat} {G H : DAG n} {x y s : Fin n}
    {candidates : List (Fin n)} {accepted : List (List (Fin n))}
    (known : drainage G x y s [] = H)
    (test : ∀ Z ∈ subsets candidates,
      (Z.all candidates.contains && nonResilient G x y [] Z && Z.all (inAncestors G [s]) &&
        H.dSeparated x y ([s] ++ Z) == some true) = decide (Z ∈ accepted))
    (equation : ∀ Z ∈ subsets candidates,
      (orderings Z).any (equationOne G x y s []) = decide (Z ∈ accepted)) :
    Agreement G x y s candidates accepted := by
  refine ⟨fun Z member => ?_, fun Z member => ?_⟩
  · rw [← chenPearlTest_iff, chenPearlTest_of_drainage_eq known, test Z member,
      decide_eq_true_iff]
  · rw [← decide_eq_true_iff (p := Z ∈ accepted), ← equation Z member, List.any_eq_true]
    simp only [equationOne_iff]

/-! ## Figure 1: `X → Y → S` -/

namespace Figure1

def x : Fin 3 := 0
def y : Fin 3 := 1
def s : Fin 3 := 2

def graph : DAG 3 := ofEdges [(x, y), (y, s)] (by decide)

theorem no_resilient_path : ¬ HasResilientPath graph x y s [] := by
  rw [← hasResilientPath_iff]
  decide

/-- The drainage graph is empty. -/
theorem drainage_empty : ∀ u v, (drainage graph x y s []).edge u v = false := by
  decide

/-- `Z = ∅` passes the test of Theorem 2, and Equation 1 holds for `Z = ()`,
that is, `(X ⊥ S | Y)_G`. -/
theorem empty_set_accepted :
    ChenPearlTest graph x y s [] (fun _ => false) [] ∧ EquationOne graph x y s [] [] := by
  rw [← chenPearlTest_iff, ← equationOne_iff]
  decide

end Figure1

/-! ## Figure 2 and its drainage graph, Figure 6 -/

namespace Figure2

def x : Fin 4 := 0
def y : Fin 4 := 1
def w : Fin 4 := 2
def s : Fin 4 := 3

def graph : DAG 4 := ofEdges [(x, y), (x, s), (y, w), (w, s)] (by decide)

/-- Figure 6. -/
def figure6 : DAG 4 := ofEdges [(x, s), (y, w), (w, s)] (by decide)

theorem no_resilient_path : ¬ HasResilientPath graph x y s [] := by
  rw [← hasResilientPath_iff]
  decide

theorem drainage_eq : drainage graph x y s [] = figure6 :=
  eq_of_edge_rank (by decide) (fun _ => rfl)

/-- Theorem 2 accepts exactly `Z = {W}`, and Equation 1 holds exactly for the
ordering `(W)`. -/
theorem agreement : Agreement graph x y s [w] [[w]] :=
  agreement_of_bool drainage_eq (by decide) (by decide)

/-- Section 2.2 removes `S` by `(Y ⊥ S | X, W)_G` and then `W` by
`(X ⊥ W | Y)_G`. -/
theorem section_two_steps :
    DSeparatedBy (Conditioning.ofPredicate graph [x, w].contains) y s ∧
      DSeparatedBy (Conditioning.ofPredicate graph [y].contains) x w := by
  rw [← dSeparated_true_iff_dSeparatedBy, ← dSeparated_true_iff_dSeparatedBy]
  decide

/-- Section 3.2 states `(X ⊥ W | Y, S)_G` for Figure 2. Conditioning on the
collider `S` opens `X → S ← W`, so the statement fails. -/
theorem collider_opened : graph.dSeparated x w [y, s] = some false := by
  decide

end Figure2

/-! ## Figures 3, 4 and 5: resilient paths of Types 1, 2 and 3 -/

namespace Figure3

def w1 : Fin 5 := 0
def w2 : Fin 5 := 1
def x : Fin 5 := 2
def y : Fin 5 := 3
def s : Fin 5 := 4

def graph : DAG 5 := ofEdges [(w2, s), (w2, x), (w1, x), (w1, y), (x, y)] (by decide)

/-- `S ← W₂ → X ← W₁ → Y` is a Type 1 resilient path. -/
theorem type_one : ResilientOne graph x y s [] :=
  ⟨[y, w1, x, w2, s], (mem_pathsBetween _ _ _ _).mp (by decide), by decide, by decide⟩

/-- `(Y ⊥ S | X, W₁)_G`, used to remove `S` from `OR(Y, X | W₁, S = 1)`. -/
theorem selection_removed :
    DSeparatedBy (Conditioning.ofPredicate graph [x, w1].contains) y s := by
  rw [← dSeparated_true_iff_dSeparatedBy]
  decide

/-- No ordered set of observed covariates satisfies Equation 1. -/
theorem no_ordering :
    ∀ Z ∈ subsets [w1, w2], ∀ order ∈ orderings Z, ¬ EquationOne graph x y s [] order := by
  intro Z hZ order horder
  rw [← equationOne_iff]
  revert Z hZ order horder
  decide

end Figure3

namespace Figure4

def x : Fin 4 := 0
def w : Fin 4 := 1
def y : Fin 4 := 2
def s : Fin 4 := 3

def graph : DAG 4 := ofEdges [(x, y), (w, y), (x, s), (w, s)] (by decide)

/-- `X → Y ← W → S` is a Type 2 resilient path. -/
theorem type_two : ResilientTwo graph x y s [] :=
  ⟨[x, y, w, s], (mem_pathsBetween _ _ _ _).mp (by decide), by decide, by decide⟩

theorem selection_removed :
    DSeparatedBy (Conditioning.ofPredicate graph [x, w].contains) y s := by
  rw [← dSeparated_true_iff_dSeparatedBy]
  decide

theorem no_ordering :
    ∀ Z ∈ subsets [w], ∀ order ∈ orderings Z, ¬ EquationOne graph x y s [] order := by
  intro Z hZ order horder
  rw [← equationOne_iff]
  revert Z hZ order horder
  decide

end Figure4

namespace Figure5

def w : Fin 4 := 0
def x : Fin 4 := 1
def y : Fin 4 := 2
def s : Fin 4 := 3

def graph : DAG 4 := ofEdges [(w, x), (w, y), (w, s), (x, y)] (by decide)

/-- `X ← W → Y` with the non-collider `W` and the path `W → S` is a Type 3
resilient path. -/
theorem type_three : ResilientThree graph x y s [] :=
  ⟨[x, w, y], w, [w, s], (mem_pathsBetween _ _ _ _).mp (by decide), by decide, by decide,
    (mem_pathsBetween _ _ _ _).mp (by decide), by decide⟩

theorem selection_removed :
    DSeparatedBy (Conditioning.ofPredicate graph [x, w].contains) y s := by
  rw [← dSeparated_true_iff_dSeparatedBy]
  decide

theorem no_ordering :
    ∀ Z ∈ subsets [w], ∀ order ∈ orderings Z, ¬ EquationOne graph x y s [] order := by
  intro Z hZ order horder
  rw [← equationOne_iff]
  revert Z hZ order horder
  decide

end Figure5

/-! ## Figure 7 (Bareinboim and Pearl 2012) -/

namespace Figure7

def x : Fin 7 := 0
def y : Fin 7 := 1
def w1 : Fin 7 := 2
def w4 : Fin 7 := 3
def w2 : Fin 7 := 4
def w3 : Fin 7 := 5
def s : Fin 7 := 6

/-- Figure 7(a). -/
def graph : DAG 7 :=
  ofEdges [(x, y), (x, w2), (x, w4), (y, w3), (y, w1), (w4, w3), (w1, w2), (w2, s), (w4, s),
    (w3, s), (w1, s)] (by decide)

/-- Figure 7(b): Figure 7(a) without `X → Y`. -/
def figure7b : DAG 7 :=
  ofEdges [(x, w2), (x, w4), (y, w3), (y, w1), (w4, w3), (w1, w2), (w2, s), (w4, s),
    (w3, s), (w1, s)] (by decide)

theorem no_resilient_path : ¬ HasResilientPath graph x y s [] := by
  rw [← hasResilientPath_iff]
  decide +kernel

theorem drainage_eq : drainage graph x y s [] = figure7b :=
  eq_of_edge_rank (by decide +kernel) (fun _ => rfl)

/-- Theorem 2 accepts exactly `{W₁, W₂, W₄}`, `{W₁, W₃, W₄}` and
`{W₁, W₂, W₃, W₄}`, and these are the sets with an ordering satisfying
Equation 1. -/
theorem agreement :
    Agreement graph x y s [w1, w2, w3, w4] [[w1, w2, w3, w4], [w1, w2, w4], [w1, w3, w4]] :=
  agreement_of_bool drainage_eq (by decide +kernel) (by decide +kernel)

end Figure7

/-! ## Figure 8 -/

namespace Figure8

def w2 : Fin 7 := 0
def u : Fin 7 := 1
def w1 : Fin 7 := 2
def x : Fin 7 := 3
def y : Fin 7 := 4
def w3 : Fin 7 := 5
def s : Fin 7 := 6

/-- Figure 8(a); `U` is latent. -/
def graph : DAG 7 :=
  ofEdges [(u, x), (u, w1), (w1, x), (w2, w1), (w2, w3), (x, y), (y, w3), (w3, s)] (by decide)

/-- Figure 8(b). The only directed path from the drain collider `W₁` to `S`
is `W₁ → X → Y → W₃ → S`; the figure keeps every arrow of it except `X → Y`. -/
def figure8b : DAG 7 :=
  ofEdges [(u, x), (u, w1), (w1, x), (w2, w1), (w2, w3), (y, w3), (w3, s)] (by decide)

theorem no_resilient_path : ¬ HasResilientPath graph x y s [] := by
  rw [← hasResilientPath_iff]
  decide +kernel

theorem drainage_eq : drainage graph x y s [] = figure8b :=
  eq_of_edge_rank (by decide +kernel) (fun _ => rfl)

/-- Theorem 2 accepts exactly `{W₂}`, `{W₁, W₂}`, `{W₂, W₃}` and
`{W₁, W₂, W₃}`, and these are the sets with an ordering satisfying
Equation 1. -/
theorem agreement :
    Agreement graph x y s [w1, w2, w3] [[w1, w2, w3], [w1, w2], [w2, w3], [w2]] :=
  agreement_of_bool drainage_eq (by decide +kernel) (by decide +kernel)

end Figure8

/-! ## Figure 9(a) (Bareinboim and Pearl 2012) -/

namespace Figure9a

def x : Fin 8 := 0
def y : Fin 8 := 1
def w1 : Fin 8 := 2
def u : Fin 8 := 3
def w4 : Fin 8 := 4
def w2 : Fin 8 := 5
def w3 : Fin 8 := 6
def s : Fin 8 := 7

/-- Figure 9(a); the dashed arc `W₄ ↔ W₃` is the latent `U → W₄`, `U → W₃`. -/
def graph : DAG 8 :=
  ofEdges [(x, y), (x, w2), (x, w4), (y, w3), (y, w1), (w4, w3), (w1, w2), (w2, s), (w4, s),
    (w3, s), (w1, s), (u, w4), (u, w3)] (by decide)

/-- Figure 9(b): Figure 9(a) without `X → Y`. -/
def figure9b : DAG 8 :=
  ofEdges [(x, w2), (x, w4), (y, w3), (y, w1), (w4, w3), (w1, w2), (w2, s), (w4, s),
    (w3, s), (w1, s), (u, w4), (u, w3)] (by decide)

theorem no_resilient_path : ¬ HasResilientPath graph x y s [] := by
  rw [← hasResilientPath_iff]
  decide +kernel

theorem drainage_eq : drainage graph x y s [] = figure9b :=
  eq_of_edge_rank (by decide +kernel) (fun _ => rfl)

/-- No candidate set passes the test of Theorem 2, and no ordered candidate
set satisfies Equation 1. -/
theorem agreement : Agreement graph x y s [w1, w2, w3, w4] [] :=
  agreement_of_bool drainage_eq (by decide +kernel) (by decide +kernel)

end Figure9a

/-! ## Figure 9(c) -/

namespace Figure9c

def w1 : Fin 6 := 0
def w3 : Fin 6 := 1
def x : Fin 6 := 2
def y : Fin 6 := 3
def w2 : Fin 6 := 4
def s : Fin 6 := 5

/-- The straight arrows of Figure 9(c). -/
def straight : DAG 6 :=
  ofEdges [(w1, x), (w1, w2), (w3, w2), (w3, y), (x, y), (w2, s)] (by decide)

/-- Figure 9(c) with the two crossing arcs read as `W₁ → Y` and `W₃ → X`. -/
def withArcs : DAG 6 :=
  ofEdges [(w1, x), (w1, w2), (w3, w2), (w3, y), (x, y), (w2, s), (w1, y), (w3, x)] (by decide)

/-- Figure 9(d). -/
def figure9d : DAG 6 :=
  ofEdges [(w1, x), (w1, w2), (w3, w2), (w3, y), (w2, s)] (by decide)

/-- `X → Y ← W₃ → W₂ → S` is a Type 2 resilient path of the straight
arrows. -/
theorem type_two_straight : ResilientTwo straight x y s [] :=
  ⟨[x, y, w3, w2, s], (mem_pathsBetween _ _ _ _).mp (by decide), by decide, by decide⟩

/-- The same list is a Type 2 resilient path once the arcs are added. -/
theorem type_two_with_arcs : ResilientTwo withArcs x y s [] :=
  ⟨[x, y, w3, w2, s], (mem_pathsBetween _ _ _ _).mp (by decide), by decide, by decide⟩

/-- With the arcs, Figure 9(c) has resilient paths of all three types. -/
theorem all_types_with_arcs :
    ResilientOne withArcs x y s [] ∧ ResilientTwo withArcs x y s [] ∧
      ResilientThree withArcs x y s [] := by
  rw [← resilientOne_iff, ← resilientTwo_iff, ← resilientThree_iff]
  decide

/-- Figure 9(d) is the drainage graph of the straight arrows. -/
theorem drainage_straight : drainage straight x y s [] = figure9d :=
  eq_of_edge_rank (by decide) (fun _ => rfl)

/-- The drainage graph of `withArcs`: Figure 9(d) together with `W₁ → Y` and
`W₃ → X`, which lie on the drain `X ← W₃ → W₂ ← W₁ → Y`. -/
def withArcsDrainage : DAG 6 :=
  ofEdges [(w1, x), (w1, w2), (w3, w2), (w3, y), (w2, s), (w1, y), (w3, x)] (by decide)

theorem drainage_with_arcs : drainage withArcs x y s [] = withArcsDrainage :=
  eq_of_edge_rank (by decide) (fun _ => rfl)

/-- With the arcs, `W₁`, `W₂` and `W₃` all induce generalized resilient
paths; without them `W₁` does not. -/
theorem resilient_covariates :
    (∀ z ∈ [w1, w2, w3], HasResilientPath withArcs x y z []) ∧
      ¬ HasResilientPath straight x y w1 [] := by
  simp only [← hasResilientPath_iff]
  decide

/-- With the arcs, no candidate set passes the separation test and no ordered
candidate set satisfies Equation 1, as the text concludes. -/
theorem agreement_with_arcs : Agreement withArcs x y s [w1, w2, w3] [] :=
  agreement_of_bool drainage_with_arcs (by decide) (by decide)

/-- For the straight arrows the separation test of Theorem 2 accepts `{W₁}`,
although Theorem 2 does not apply because of the resilient path; Equation 1
holds for no ordered candidate set. -/
theorem straight_test :
    ChenPearlTest straight x y s [] [w1, w2, w3].contains [w1] ∧
      ∀ Z ∈ subsets [w1, w2, w3], ∀ order ∈ orderings Z, ¬ EquationOne straight x y s [] order := by
  refine ⟨?_, ?_⟩
  · rw [← chenPearlTest_iff]
    decide
  · intro Z hZ order horder
    rw [← equationOne_iff]
    revert Z hZ order horder
    decide

end Figure9c

end

end OpenCausalScience.Papers.ChenPearl2013.Figures
