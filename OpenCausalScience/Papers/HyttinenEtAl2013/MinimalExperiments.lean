module
public import OpenCausalScience.Discovery.SeparatingSystem

/-! Hyttinen, Eberhardt and Hoyer, *Experiment Selection for Causal Discovery*, JMLR 14 (2013)
3041–3071: the designs in Figures 2, 3 and 6 and the counts stated in §4 and Figure 4.
https://jmlr.org/papers/v14/hyttinen13a.html

The variables `x₁, …, x_n` are the `Fin n` indices `0, …, n - 1`, and the experiments
`J₁, …, J_K` are the `Fin K` indices `0, …, K - 1`. Lemmas 8 and 10 and Eq. (1) are proved in
`OpenCausalScience.Discovery.SeparatingSystem`. The Sperner bound in Eq. (2) is proved in the
analysis module `OpenCausalScienceAnalysis.Discovery.HyttinenSperner`. -/

namespace OpenCausalScience.Papers.HyttinenEtAl2013.MinimalExperiments

open OpenCausalScience.Discovery.SeparatingSystem

@[expose] public section

/-- A design given by the lists of intervened variables of its experiments. -/
def listedDesign {K n : Nat} (sets : List (List (Fin n))) : Fin K → Fin n → Bool :=
  fun k v => (sets[k.val]?.getD []).contains v

/-! ## Figures 1 and 2: three variables `x, y, z` -/

/-- Single interventions on `x` and on `y` (Figure 2, top). -/
def singleXY : Fin 2 → Fin 3 → Bool := listedDesign [[0], [1]]

/-- Single interventions on `x`, on `y` and on `z` (Figure 2, bottom). -/
def singleXYZ : Fin 3 → Fin 3 → Bool := listedDesign [[0], [1], [2]]

/-- The double interventions of Figure 1 (ii)–(iv). -/
def doubleInterventions : Fin 3 → Fin 3 → Bool := listedDesign [[0, 1], [0, 2], [1, 2]]

/-- Two single interventions satisfy the unordered pair condition for all pairs but not the
ordered one. Three single or three double interventions satisfy the ordered pair condition. -/
theorem figure2_designs :
    SeparatingSystem singleXY ∧ ¬ CompletelySeparatingSystem singleXY ∧
      CompletelySeparatingSystem singleXYZ ∧ CompletelySeparatingSystem doubleInterventions := by
  decide

/-- For three variables, `2 = ⌈log₂ 3⌉` and `c(3) = 3` experiments are necessary and
sufficient (pp. 3050 and 3052). -/
theorem three_variable_counts : ceilLog2 3 = 2 ∧ orderedMinimum 3 = 3 := by decide

/-! ## Figure 3: binary numbering -/

/-- `J₁ = {x₂, x₄, x₆}`, `J₂ = {x₃, x₄, x₇}`, `J₃ = {x₅, x₆, x₇}`. -/
def figure3 : Fin 3 → Fin 7 → Bool := listedDesign [[1, 3, 5], [2, 3, 6], [4, 5, 6]]

/-- The index set of `x_i` is the binary numeral of `i - 1`. -/
theorem figure3_eq_binaryDesign : figure3 = binaryDesign 3 7 := by
  funext k v
  revert k v
  decide

theorem figure3_separatingSystem : SeparatingSystem figure3 := by
  rw [figure3_eq_binaryDesign]
  exact binaryDesign_separatingSystem (by decide)

/-- An eighth variable still fits into three experiments, while nine variables need four
(Figure 3 caption). -/
theorem figure3_counts : ceilLog2 7 = 3 ∧ ceilLog2 8 = 3 ∧ ceilLog2 9 = 4 := by decide

theorem nine_variables_exceed_three_experiments :
    ¬ ∃ J : Fin 3 → Fin 9 → Bool, SeparatingSystem J := by
  rw [exists_separatingSystem_iff]
  decide

/-! ## Figure 4 -/

/-- At 100 variables, 7 experiments are needed for the unordered and 9 for the ordered pair
condition. -/
theorem hundred_variable_counts : ceilLog2 100 = 7 ∧ orderedMinimum 100 = 9 := by decide

/-- At `n = 70` the counts differ by one experiment, since `choose 8 4 = 70`; at `n = 71` they
differ by two. -/
theorem seventy_variable_counts :
    ceilLog2 70 = 7 ∧ orderedMinimum 70 = 8 ∧ ceilLog2 71 = 7 ∧ orderedMinimum 71 = 9 := by
  decide

/-- The right end of the plotted range. -/
theorem five_thousand_variable_counts : ceilLog2 5000 = 13 ∧ orderedMinimum 5000 = 15 := by
  decide

/-! ## Figure 6: index sets of size two -/

/-- `J₁ = {x₁, x₂, x₃}`, `J₂ = {x₁, x₄, x₅}`, `J₃ = {x₂, x₄, x₆}`, `J₄ = {x₃, x₅, x₆}`. -/
def figure6 : Fin 4 → Fin 6 → Bool := listedDesign [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]

/-- The index sets are the six 2-subsets of `{1, 2, 3, 4}` in the order of Figure 6. -/
theorem figure6_eq_constantWeightDesign : figure6 = constantWeightDesign 4 2 6 := by
  funext k v
  revert k v
  decide

theorem figure6_completelySeparating : CompletelySeparatingSystem figure6 := by
  rw [figure6_eq_constantWeightDesign]
  exact constantWeightDesign_completelySeparating (by decide)

/-- Four experiments are the least for six variables under the ordered pair condition. -/
theorem figure6_count : orderedMinimum 6 = 4 := by decide

end

end OpenCausalScience.Papers.HyttinenEtAl2013.MinimalExperiments
