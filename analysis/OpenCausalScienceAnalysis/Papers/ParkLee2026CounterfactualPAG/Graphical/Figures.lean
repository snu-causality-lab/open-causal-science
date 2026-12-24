import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Tools
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Mec.PMG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Mec.Enum

set_option linter.unusedSectionVars false

/-!
# Figure 2 and the pc-relation example of Section 3.2

Figure `fig:prelim-graphs` (`figures/fig_prelim_graph_relations.tex`):

* `G`: `A → C, B → C, C → Y, B → Y` with confounders `A ↔ C`, `B ↔ Y`;
* `M₁`: `A ↔ C, B ↔ C, C → Y, B → Y`;  `M₂`: `A → C, B → C, C → Y, B → Y`;
* `P`: `A o→ C, B o→ C, C → Y, B → Y`.

The caption asserts that `G` induces `M₂`, that `M₁` and `M₂` are Markov equivalent, and that
both belong to the class represented by `P`.  We check these and that `P` is exactly the PAG of
the class.  Section 3.2 asserts `A ∈ pc(B)_P`, `B ∈ pc(Y)_P`, but `A ∉ pc(Y)_P = {B, Y}`
(visibility evaluated in `P`).  All checks are kernel computations.
-/

open Finset

namespace Mec.CtfMec

open Mec Mec.PMGVis

namespace Fig2

/-- `A = 0`, `B = 1`, `C = 2`, `Y = 3`. -/
abbrev A : Fin 4 := 0
abbrev B : Fin 4 := 1
abbrev C : Fin 4 := 2
abbrev Y : Fin 4 := 3

def G : ADMG 4 where
  dir i j := decide ((i = A ∧ j = C) ∨ (i = B ∧ j = C) ∨ (i = C ∧ j = Y) ∨ (i = B ∧ j = Y))
  bi i j := decide ((i = A ∧ j = C) ∨ (i = C ∧ j = A) ∨ (i = B ∧ j = Y) ∨ (i = Y ∧ j = B))

def M1 : ADMG 4 where
  dir i j := decide ((i = C ∧ j = Y) ∨ (i = B ∧ j = Y))
  bi i j := decide ((i = A ∧ j = C) ∨ (i = C ∧ j = A) ∨ (i = B ∧ j = C) ∨ (i = C ∧ j = B))

def M2 : ADMG 4 where
  dir i j := decide ((i = A ∧ j = C) ∨ (i = B ∧ j = C) ∨ (i = C ∧ j = Y) ∨ (i = B ∧ j = Y))
  bi _ _ := false

def P : PMG 4 where
  m i j :=
    if (i = A ∧ j = C) ∨ (i = B ∧ j = C) ∨ (i = C ∧ j = Y) ∨ (i = B ∧ j = Y) then some .arrow
    else if (i = C ∧ j = A) ∨ (i = C ∧ j = B) then some .circle
    else if (i = Y ∧ j = C) ∨ (i = Y ∧ j = B) then some .tail
    else none

def E : List (Fin 4 × Fin 4) := [(A, C), (B, C), (C, Y), (B, Y)]

theorem G_wf : G.WF := by decide

/-- Caption: `G` induces `M₂`. -/
theorem induces_M2 : G.mag = M2 := by decide

theorem M2_isMAG : M2.IsMAG := by decide

/-- Caption: `M₁` and `M₂` are Markov equivalent MAGs. -/
theorem mec_M1 : MEC M2 M1 := by decide +kernel

theorem hE : ∀ i j, M2.adj i j = true ↔ (i, j) ∈ E ∨ (j, i) ∈ E := by decide

/-- Every MAG of the class has the non-circle marks of `P`. -/
theorem fixed_marks : ∀ M, MEC M2 M →
    ∀ i j, P.m i j ≠ some .circle → P.m i j ≠ none → M.markAt i j = P.m i j :=
  MEC.forall_of_orient E hE M2_isMAG (by decide +kernel)

/-- Caption: `P` represents the class of `M₁` and `M₂`. -/
theorem isPAG : IsPAG P M2 := by
  refine isPAG_of_marks M2_isMAG (by decide) ?_ ?_
  · intro i j h
    have hij : (i = C ∧ j = A) ∨ (i = C ∧ j = B) := by
      revert i j
      decide
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨M2, MEC.refl M2_isMAG, by decide⟩, ⟨M1, mec_M1, by decide⟩⟩
    · exact ⟨⟨M2, MEC.refl M2_isMAG, by decide⟩, ⟨M1, mec_M1, by decide⟩⟩
  · intro i j k hk hkc M hM
    have h := fixed_marks M hM i j (by rw [hk]; simpa using hkc) (by rw [hk]; simp)
    rw [h, hk]

/-- Section 3.2: the pc relation is not transitive on `P`. -/
theorem pc_example :
    PCRel P Finset.univ B A ∧ PCRel P Finset.univ Y B ∧ ¬ PCRel P Finset.univ Y A ∧
      ∀ w, PCRel P Finset.univ Y w ↔ (w = B ∨ w = Y) := by
  decide

end Fig2

end Mec.CtfMec
