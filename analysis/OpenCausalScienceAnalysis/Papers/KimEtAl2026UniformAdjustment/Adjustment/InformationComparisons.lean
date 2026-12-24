import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.CondMI

/-!
# Adjustment information under the two comparison operations (Corollary 16, non-strict steps)

Runge's adjustment information is `J_Z = I(Z;Y|A) − I(A;Z)`.  The proof of Corollary 16 in arXiv:2612.33308v1
(`cor:information`) repeats for `J_Z` the two comparisons of Lemma 9 (`lem:comparisons`):

* *addition*: if the added covariates `D` are independent of the treatment given `Z`, then
  `I(A;(Z,D)) = I(A;Z)` and `I(Z;Y|A) ≤ I((Z,D);Y|A)`, so `J` does not decrease;
* *deletion*: if the deleted covariates `D` are independent of the outcome given `(A,Z)`, then
  `I((Z,D);Y|A) = I(Z;Y|A)` and `I(A;Z) ≤ I(A;(Z,D))`, so `J` does not decrease either.

The treatment variable can be a measurable tuple of joint treatments. The conditional
mutual information `Mec.CommonOpt.condMI` takes values in `[0,∞]` and has chain rule `condMI_chain` and `condMI_eq_zero_iff` (vanishing is Mathlib's `CondIndepFun`).
The comparisons of `J` are stated without subtraction, `J_Z ≤ J_{Z'}` as
`I(Z;Y|A) + I(A;Z') ≤ I(Z';Y|A) + I(A;Z)`, so they hold also when terms are infinite. These statements verify the two comparison
operations under their conditional independence premises. Corollary 16's strict comparisons
use the distributions of Lemmas 13–14.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NPAdjustment.InformationComparisons

open Mec.CommonOpt

variable {Ω 𝒜 𝒴 ζ δ : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] [Nonempty 𝒜]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace ζ] [StandardBorelSpace ζ] [Nonempty ζ]
  [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
  (P : Measure Ω) [IsFiniteMeasure P]
  {A : Ω → 𝒜} {Y : Ω → 𝒴} {Z : Ω → ζ} {D : Ω → δ}

/-- Addition of covariates that are independent of the treatment given `Z`. -/
theorem info_addition (hA : Measurable A) (hY : Measurable Y) (hZ : Measurable Z)
    (hD : Measurable D)
    (hCI : CondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le D A P) :
    condMI P A (fun ω => (Z ω, D ω)) (fun _ => ()) = condMI P A Z (fun _ => ()) ∧
      condMI P Z Y A ≤ condMI P (fun ω => (Z ω, D ω)) Y A := by
  have h0 : condMI P D A Z = 0 := (condMI_eq_zero_iff P hD hA hZ).mpr hCI
  have h1 : condMI P D A (fun ω => ((), Z ω)) = 0 := by
    rw [condMI_congr_cond P hD hA hZ (measurable_const.prodMk hZ) (f := fun z => ((), z))
      (g := Prod.snd) (measurable_const.prodMk measurable_id) measurable_snd
      (fun _ => rfl) (fun _ => rfl)]
    exact h0
  constructor
  · rw [condMI_symm P hA (hZ.prodMk hD) measurable_const,
      condMI_chain P hZ hD hA measurable_const, condMI_symm P hA hZ measurable_const, h1,
      add_zero]
  · rw [condMI_chain P hZ hD hY hA]
    exact le_self_add

/-- Deletion of covariates that are independent of the outcome given the treatment and `Z`. -/
theorem info_deletion (hA : Measurable A) (hY : Measurable Y) (hZ : Measurable Z)
    (hD : Measurable D)
    (hCI : CondIndepFun (MeasurableSpace.comap (fun ω => (A ω, Z ω)) inferInstance)
      (hA.prodMk hZ).comap_le D Y P) :
    condMI P (fun ω => (Z ω, D ω)) Y A = condMI P Z Y A ∧
      condMI P A Z (fun _ => ()) ≤ condMI P A (fun ω => (Z ω, D ω)) (fun _ => ()) := by
  have h0 : condMI P D Y (fun ω => (A ω, Z ω)) = 0 :=
    (condMI_eq_zero_iff P hD hY (hA.prodMk hZ)).mpr hCI
  constructor
  · rw [condMI_chain P hZ hD hY hA, h0, add_zero]
  · rw [condMI_symm P hA (hZ.prodMk hD) measurable_const,
      condMI_chain P hZ hD hA measurable_const, condMI_symm P hA hZ measurable_const]
    exact le_self_add

/-- **Adjustment information does not decrease under an addition step**:
`J_Z ≤ J_{(Z,D)}`, written without subtraction. -/
theorem info_addition_J (hA : Measurable A) (hY : Measurable Y) (hZ : Measurable Z)
    (hD : Measurable D)
    (hCI : CondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le D A P) :
    condMI P Z Y A + condMI P A (fun ω => (Z ω, D ω)) (fun _ => ()) ≤
      condMI P (fun ω => (Z ω, D ω)) Y A + condMI P A Z (fun _ => ()) := by
  obtain ⟨same, more⟩ := info_addition P hA hY hZ hD hCI
  rw [same]
  exact add_le_add_left more _

/-- **Adjustment information does not decrease under a deletion step**:
`J_{(Z,D)} ≤ J_Z`, written without subtraction. -/
theorem info_deletion_J (hA : Measurable A) (hY : Measurable Y) (hZ : Measurable Z)
    (hD : Measurable D)
    (hCI : CondIndepFun (MeasurableSpace.comap (fun ω => (A ω, Z ω)) inferInstance)
      (hA.prodMk hZ).comap_le D Y P) :
    condMI P (fun ω => (Z ω, D ω)) Y A + condMI P A Z (fun _ => ()) ≤
      condMI P Z Y A + condMI P A (fun ω => (Z ω, D ω)) (fun _ => ()) := by
  obtain ⟨same, less⟩ := info_deletion P hA hY hZ hD hCI
  rw [same]
  exact add_le_add_right less _

end NPAdjustment.InformationComparisons
