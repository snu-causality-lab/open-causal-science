import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalEvidenceMoments

/-! Uniform centered and dual contrasts over the rationals give actual
finite SCMs at nearby rational cumulant vectors. -/

namespace CtfLean.EvidenceCumulants

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels EvidenceMixedMoments CombinatorialCumulants
open RationalWitnessWeights CliqueRootRecording UniformCenteredBasis LocalResponseTables
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, Nonempty (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)] [∀ v, DecidableEq (ResponseTable Value graph v)]

private theorem cast_uniform {A : Type} [Fintype A] (a : A) :
    ((uniform (K := ℚ) a : ℚ) : ℝ) = uniform (K := ℝ) a := by
  simp [uniform]

private theorem cast_dual {A : Type} [Fintype A] [DecidableEq A] (base : A)
    (index : Index base) (table : A) :
    ((dual (K := ℚ) base index table : ℚ) : ℝ) = dual (K := ℝ) base index table := by
  have indicatorCast (a b : A) :
      ((UniformCenteredBasis.indicator (K := ℚ) a b : ℚ) : ℝ) =
        UniformCenteredBasis.indicator (K := ℝ) a b := by
    by_cases equal : b = a <;> simp [UniformCenteredBasis.indicator, equal]
  simp only [dual, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, indicatorCast]

/-- At every nearby rational vector of connected cumulants, the finite
model strict positivity, full support, and exact rational roots coexist. -/
theorem open_rational_uniform_cumulants
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (base : (v : V) → ResponseTable Value graph v) :
    let B := fun v => Index (base v)
    ∃ box : Set (Label (Connected bidirected) B → ℚ),
      IsOpen box ∧ (0 : Label (Connected bidirected) B → ℚ) ∈ box ∧
      ∀ target ∈ box, ∃ (m : RealWeights.PositiveModel.{0,0} Value graph bidirected)
        (finite : Fintype m.State),
        (∃ roots : Presentation m, ∀ r a, IsRational (roots.weight r a)) ∧
        RationalRows m.law ∧
        (∀ tables : ResponseState Value graph,
          0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables)) ∧
        letI := finite
        HasCumulants (centeredMoment bidirected m (fun v => primal (base v)))
          (zeroExtend (fun key => (target key : ℝ))) := by
  let defaultBasis (v : V) : Index (base v) :=
    Classical.choice (index_nonempty (base v) (two_response_tables atLeastTwo v))
  have centered (v : V) (b : Index (base v)) :
      expectation (fun r => ((uniform (K := ℚ) r : ℚ) : ℝ)) (primal (base v) b) = 0 := by
    simpa only [cast_uniform] using primal_centered (K := ℝ) (base v) b
  have paired (v : V) (b c : Index (base v)) :
      expectation (fun r => ((uniform (K := ℚ) r : ℚ) : ℝ))
        (fun r => primal (K := ℝ) (base v) b r * (dual (K := ℚ) (base v) c r : ℝ)) =
        if b = c then 1 else 0 := by
    simp only [cast_uniform, cast_dual]
    exact dual_pairing (K := ℝ) (base v) b c
  obtain ⟨box, openBox, zeroIn, realized⟩ :=
    open_rational_partition_moments bidirected symmetric defaultBasis
      (fun _ => uniform) (fun v => primal (base v)) (fun v => dual (base v))
      (fun v => uniform_positive (base v)) (fun v => uniform_total (base v))
      centered (fun v => dual_centered (base v)) paired
  refine ⟨box, openBox, zeroIn, ?_⟩
  intro target inBox
  obtain ⟨m, finite, roots, rows, fullSupport, moments⟩ := realized target inBox
  let _ := finite
  refine ⟨m, finite, roots, rows, fullSupport, ?_⟩
  classical
  constructor
  · intro requested
    have empty_not_connected : ¬ Connected bidirected (∅ : Finset V) :=
      fun h => Finset.not_nonempty_empty h.1
    simp only [zeroExtend, dite_eq_right empty_not_connected]
  · intro active requested _
    exact (partitionMoment_zeroExtend (fun key => (target key : ℝ)) active requested).trans
      (moments active requested).symm

#print axioms open_rational_uniform_cumulants

end CtfLean.EvidenceCumulants
