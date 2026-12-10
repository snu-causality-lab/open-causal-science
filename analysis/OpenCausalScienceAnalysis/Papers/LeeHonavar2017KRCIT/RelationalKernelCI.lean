module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A Kernel Conditional Independence Test for Relational Data

Lee and Honavar, UAI 2017, PMLR R15:11–20, §3.1 and §4.1–§4.4.
<https://proceedings.mlr.press/r15/lee17a.html>
Proceedings PDF SHA-256
`783d846ae9d6fae53b3e8b4b631aac10ce876b27065d1f8448bd548e7092b39d`.

We check exogenous-noise forms of Propositions 1 and 2, the finite Gram matrices
in Equations (1) and (2) and Algorithm 1, and the population-level conditional
independence calculation in a fixed stratum of Section 4.3. The latter works
with conditional row laws and conditional row weights in that stratum. A
three-row counterexample satisfies the pairwise and homogeneity conditions
of both Conditions 4 and 5 with constant conditioning variables. Its
all-false probability is twice that of three independent fair rows.
-/

@[expose] public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace OpenCausalScienceAnalysis.Papers.LeeHonavar2017KRCIT.RelationalKernelCI

/-! ## Tied and disjoint ancestral sources -/

/-- The tied-mechanism form of Proposition 1 after reindexing the two
ancestral noise families along the rooted isomorphism. The common measurable
function represents the matched structural computation. -/
theorem same_law_of_tied_ancestor_noises {Ω Ω' I E X : Type*} [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure Ω'} (noise : I → Ω → E) (noise' : I → Ω' → E)
    (hmeas : ∀ i, Measurable (noise i)) (hmeas' : ∀ i, Measurable (noise' i))
    (hind : iIndepFun noise μ) (hind' : iIndepFun noise' ν)
    (hlaws : ∀ i, μ.map (noise i) = ν.map (noise' i))
    (outcome : (I → E) → X) (houtcome : Measurable outcome) :
    μ.map (fun ω => outcome (fun i => noise i ω)) =
      ν.map (fun ω => outcome (fun i => noise' i ω)) := by
  have htotal : μ.map (fun ω i => noise i ω) = ν.map (fun ω i => noise' i ω) := by
    rw [hind.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable),
      hind'.map_fun_eq_pi_map (fun i => (hmeas' i).aemeasurable)]
    exact congrArg Measure.pi (funext hlaws)
  change μ.map (outcome ∘ fun ω i => noise i ω) =
    ν.map (outcome ∘ fun ω i => noise' i ω)
  rw [← Measure.map_map houtcome (Measurable.of_eval hmeas),
    ← Measure.map_map houtcome (Measurable.of_eval hmeas'), htotal]

/-- The independent-noise formulation of Proposition 2. Each endpoint is
a measurable function of the noises in its own ancestral set. -/
theorem independent_of_disjoint_ancestor_noises {Ω I E X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} (noise : I → Ω → E) (hmeas : ∀ i, Measurable (noise i))
    (hind : iIndepFun noise μ) (left right : Set I) (hdisjoint : Disjoint left right)
    (fx : (left → E) → X) (fy : (right → E) → Y)
    (hfx : Measurable fx) (hfy : Measurable fy) :
    IndepFun (fun ω => fx (fun i => noise i ω)) (fun ω => fy (fun i => noise i ω)) μ :=
  (iIndepFun.indepFun_set left right hdisjoint hind hmeas).comp hfx hfy

/-! ## Kernel construction -/

noncomputable section

variable {Row Item : Type*} [Fintype Item] [Fintype Row]

/-- An incidence matrix for the finite sets of item attributes visited by
each row. -/
def incidence (items : Row → Finset Item) : Matrix Row Item ℝ := by
  classical
  exact fun i a => if a ∈ items i then 1 else 0

/-- Equation (1), the R-convolution of the item-attribute kernel. -/
def convolution (items : Row → Finset Item) (base : Matrix Item Item ℝ) :
    Matrix Row Row ℝ :=
  fun i j => ∑ a ∈ items i, ∑ b ∈ items j, base a b

omit [Fintype Row] in
theorem convolution_eq_congruence (items : Row → Finset Item) (base : Matrix Item Item ℝ) :
    convolution items base = incidence items * base * (incidence items)ᴴ := by
  classical
  ext i j
  simp only [convolution, incidence, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_comm

omit [Fintype Row] in
/-- Equation (1) is positive semidefinite whenever the item-attribute base
Gram matrix is positive semidefinite. -/
theorem convolution_posSemidef (items : Row → Finset Item) {base : Matrix Item Item ℝ}
    (hbase : base.PosSemidef) : (convolution items base).PosSemidef := by
  rw [convolution_eq_congruence]
  exact hbase.mul_mul_conjTranspose_same (incidence items)

omit [Fintype Row] in
/-- The Dirac shortest-path graph kernel of Section 4.1 counts matched
signatures. Take `Item` to index all tagged node pairs across the contexts
and give a pair the signature (source label, target label, distance). -/
theorem dirac_shortest_path_gram_posSemidef {Signature : Type*} [DecidableEq Signature]
    (pairs : Row → Finset Item) (signature : Item → Signature) :
    (convolution pairs (fun a b => if signature a = signature b then 1 else 0)).PosSemidef := by
  have h := (Matrix.PosSemidef.one : (1 : Matrix Signature Signature ℝ).PosSemidef)
  have hmatrix : (1 : Matrix Signature Signature ℝ).submatrix signature signature =
      (fun a b => if signature a = signature b then 1 else 0) := by
    ext a b
    simp [Matrix.one_apply]
  exact convolution_posSemidef pairs (hmatrix ▸ h.submatrix signature)

omit [Fintype Item] in
/-- The product of structural and value kernels in Section 4.1. -/
theorem item_attribute_gram_posSemidef {structureGram valueGram : Matrix Item Item ℝ}
    (hstructure : structureGram.PosSemidef) (hvalue : valueGram.PosSemidef) :
    (structureGram ⊙ valueGram).PosSemidef :=
  hstructure.hadamard hvalue

omit [Fintype Row] in
/-- Equation (2) with the entrywise product in Algorithm 1 line 5.
The public implementation uses an entrywise product in
`with_graph_kernel_ci_test` in
<https://github.com/sanghack81/KRCIT/blob/80c9071b8dc62c2d23e10a7d3ab531a6696bfe8a/uai2017experiments/new_algos.py>. -/
theorem conditioning_gram_posSemidef
    {contextU contextV contextW valueW : Matrix Row Row ℝ}
    (hu : contextU.PosSemidef) (hv : contextV.PosSemidef)
    (hw : contextW.PosSemidef) (hvalue : valueW.PosSemidef) :
    (valueW ⊙ (contextU ⊙ contextV ⊙ contextW)).PosSemidef :=
  hvalue.hadamard ((hu.hadamard hv).hadamard hw)

/-- Replacing Algorithm 1's entrywise product by matrix multiplication can
lose symmetry, even for two positive semidefinite inputs. -/
theorem matrix_product_can_fail_to_be_a_gram :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef ∧ B.PosSemidef ∧
      ¬ (A * B).PosSemidef := by
  let A := Matrix.diagonal (![(1 : ℝ), 2] : Fin 2 → ℝ)
  let B := Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
  refine ⟨A, B, ?_, ?_, ?_⟩
  · refine Matrix.posSemidef_diagonal_iff.2 ?_
    intro i
    fin_cases i <;> norm_num
  · simpa [B] using Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℝ))
  · intro h
    have hsymm := h.isHermitian.apply 0 1
    norm_num [A, B, Matrix.diagonal_mul, Matrix.vecMulVec] at hsymm

end

/-! ## Population flattening in a fixed conditioning stratum -/

section Flatten

variable {I U V : Type*} [Fintype I] [Fintype U] [Fintype V]

/-- The two marginals of a finite joint probability table. -/
def leftMass (mass : U → V → ℚ) (u : U) : ℚ := ∑ v, mass u v

def rightMass (mass : U → V → ℚ) (v : V) : ℚ := ∑ u, mass u v

def Factors (mass : U → V → ℚ) : Prop :=
  ∀ u v, mass u v = leftMass mass u * rightMass mass v

/-- Given `(W,G)=(w,g)`, the probability of choosing row `i` is
`weight i`. The law of the row conditioned on that stratum is `row i`. -/
def pooled (weight : I → ℚ) (row : I → U → V → ℚ) : U → V → ℚ :=
  fun u v => ∑ i, weight i * row i u v

omit [Fintype U] in
theorem pooled_leftMass (weight : I → ℚ) (row : I → U → V → ℚ) (u : U) :
    leftMass (pooled weight row) u = ∑ i, weight i * leftMass (row i) u := by
  simp only [leftMass, pooled, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype V] in
theorem pooled_rightMass (weight : I → ℚ) (row : I → U → V → ℚ) (v : V) :
    rightMass (pooled weight row) v = ∑ i, weight i * rightMass (row i) v := by
  simp only [rightMass, pooled, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype U] [Fintype V] in
/-- Condition 4's population calculation. A common joint law on the active
rows is exactly the pooled law, regardless of dependence across rows. -/
theorem pooled_eq_common_joint (weight : I → ℚ) (row : I → U → V → ℚ)
    (mass : U → V → ℚ) (hnorm : ∑ i, weight i = 1)
    (hcommon : ∀ i, weight i ≠ 0 → row i = mass) :
    pooled weight row = mass := by
  funext u v
  have h : ∀ i, weight i * row i u v = weight i * mass u v := by
    intro i
    by_cases hi : weight i = 0
    · simp [hi]
    · rw [hcommon i hi]
  simp only [pooled, h, ← Finset.sum_mul, hnorm, one_mul]

/-- Condition 5's null calculation. It suffices that the conditional right
margin is shared across active rows and that each active row factors. -/
theorem pooled_factors_of_common_right (weight : I → ℚ) (row : I → U → V → ℚ)
    (right : V → ℚ) (hnorm : ∑ i, weight i = 1)
    (hcommon : ∀ i, weight i ≠ 0 → rightMass (row i) = right)
    (hrow : ∀ i, weight i ≠ 0 → Factors (row i)) : Factors (pooled weight row) := by
  intro u v
  rw [pooled_leftMass, pooled_rightMass]
  have hmarginal : ∀ i, weight i * rightMass (row i) v = weight i * right v := by
    intro i
    by_cases hi : weight i = 0
    · simp [hi]
    · rw [hcommon i hi]
  have hjoint : ∀ i, weight i * row i u v =
      (weight i * leftMass (row i) u) * right v := by
    intro i
    by_cases hi : weight i = 0
    · simp [hi]
    · rw [hrow i hi u v, hcommon i hi, mul_assoc]
  simp only [pooled, hmarginal, hjoint, ← Finset.sum_mul, hnorm, one_mul]

end Flatten

/-! ## Mixing distinct conditional laws can change independence -/

def evenWeight (_ : Bool) : ℚ := 1 / 2

def contextMass (i u v : Bool) : ℚ := if u = i ∧ v = i then 1 else 0

def agreementMass (i u v : Bool) : ℚ := if xor u v = i then 1 / 2 else 0

/-- Flattening two deterministic row-specific product laws can create
dependence if the differing context is omitted from the stratum. -/
theorem pooling_can_create_dependence :
    (∀ i, Factors (contextMass i)) ∧ ¬ Factors (pooled evenWeight contextMass) := by
  constructor
  · intro i u v
    cases i <;> cases u <;> cases v <;>
      norm_num [contextMass, leftMass, rightMass, Fintype.sum_bool]
  · intro h
    have hcell := h false false
    norm_num [contextMass, pooled, evenWeight, leftMass, rightMass, Fintype.sum_bool] at hcell

/-- The cancellation caveat in Section 4.3. Each row is dependent, but
the same signs and opposite signs of dependence yield an independent mixture. -/
theorem pooling_can_cancel_dependence :
    (∀ i, ¬ Factors (agreementMass i)) ∧ Factors (pooled evenWeight agreementMass) := by
  constructor
  · intro i h
    have hcell := h false false
    cases i <;>
      norm_num [agreementMass, leftMass, rightMass, Fintype.sum_bool, xor] at hcell
  · intro u v
    cases u <;> cases v <;>
      norm_num [agreementMass, pooled, evenWeight, leftMass, rightMass, Fintype.sum_bool, xor]

/-- Row 0 observes `U=V=W` and row 1 observes `U=V=¬W`.
Each row uses a fair conditioning bit and may draw it independently. -/
def conditionalContextMass (i w : Bool) : Bool → Bool → ℚ :=
  contextMass (xor i w)

/-- The common row law in the population calculation must be a law
conditional on the stratum. Here the unconditional joint laws coincide
and each row factors given its conditioning bit. Pooling the two
conditional laws at `W=false` creates dependence. -/
theorem equal_unconditional_row_laws_allow_conditional_mixture_dependence :
    pooled evenWeight (conditionalContextMass false) =
      pooled evenWeight (conditionalContextMass true) ∧
    (∀ i w, Factors (conditionalContextMass i w)) ∧
    ¬ Factors (pooled evenWeight (fun i => conditionalContextMass i false)) := by
  refine ⟨?_, fun i w => pooling_can_create_dependence.1 (xor i w), ?_⟩
  · funext u v
    cases u <;> cases v <;>
      norm_num [pooled, evenWeight, conditionalContextMass, contextMass, Fintype.sum_bool, xor]
  · simpa [conditionalContextMass] using pooling_can_create_dependence.2

/-! ## Pairwise independence versus joint independence -/

def parityRow (i : Fin 3) (ω : Bool × Bool) : Bool :=
  if i = 0 then ω.1 else if i = 1 then ω.2 else xor ω.1 ω.2

/-- Number of outcomes of an event on the four equiprobable coin pairs. -/
def outcomeCount (event : Bool × Bool → Bool) : ℕ :=
  (Finset.univ.filter fun ω => event ω = true).card

theorem parity_rows_fair : ∀ (i : Fin 3) (v : Bool),
    outcomeCount (fun ω => parityRow i ω == v) = 2 := by
  decide

theorem parity_rows_pairwise_independent : ∀ (i j : Fin 3), i ≠ j → ∀ (v w : Bool),
    outcomeCount (fun ω => (parityRow i ω == v) && (parityRow j ω == w)) = 1 := by
  decide

/-- Every named row has the same fair law and each pair has the product law.
The all-false triple instead has probability 1/4, whereas independent fair
rows would give 1/8. Taking the other row entries and conditioning variables
constant gives the same counterexample for the pairwise clauses in both
Conditions 4 and 5. -/
theorem pairwise_and_homogeneous_not_iid :
    (∀ (i : Fin 3) (v : Bool), outcomeCount (fun ω => parityRow i ω == v) = 2) ∧
    (∀ (i j : Fin 3), i ≠ j → ∀ (v w : Bool),
      outcomeCount (fun ω => (parityRow i ω == v) && (parityRow j ω == w)) = 1) ∧
    outcomeCount (fun ω => !parityRow 0 ω && !parityRow 1 ω && !parityRow 2 ω) = 1 ∧
    (1 / 4 : ℚ) ≠ (1 / 2) ^ 3 := by
  refine ⟨parity_rows_fair, parity_rows_pairwise_independent, ?_, ?_⟩
  · decide
  · norm_num

end OpenCausalScienceAnalysis.Papers.LeeHonavar2017KRCIT.RelationalKernelCI
