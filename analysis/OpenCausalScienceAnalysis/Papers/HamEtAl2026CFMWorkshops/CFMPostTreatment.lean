module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural bias in a fixed post-treatment query

Ham et al., *Causal Foundation Models Perform Better without Post-treatment
Variables* (ICML FMSD 2026), Eq. (1), Proposition 3.1, and Appendix C.1–C.3
through Proposition C.6.
<https://openreview.net/forum?id=ULoLF1aOo1>
Paper PDF SHA-256 `1d431a3b3fee3624fc2a9911c97620318bcd528fcc33a675086c57dac04d58c5`.
<https://www.sanghacklee.me/assets/2026-ICML-FMSD-causal-foundation-models-poster.pdf>

The same bias identity appears in *A Structural View of Query
Misspecification in Causal Foundation Models* (ICML SPIGM 2026),
Proposition 5.1 and Appendix B.1.
<https://openreview.net/forum?id=HZ2mgJ8OJs>

The population measure represents the law at fixed pretreatment covariates.
The query uses the same post-treatment value in both arm-specific conditional
means. The decomposition allows arbitrary dependence between potential
outcomes and the post-treatment variable. Finite populations give explicit
conditional means on positive-mass fibers. The independent-noise mediator
calculation uses a product population. The collider calculation uses the
affine Gaussian conditional-mean formula as a hypothesis.
-/

@[expose] public section

namespace OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMPostTreatment

open scoped BigOperators Topology
open Classical Filter

noncomputable section

/-- A finite conditional population at a fixed baseline covariate value. -/
structure Population (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg_mass : ∀ ω, 0 ≤ mass ω
  total_mass : ∑ ω, mass ω = 1

namespace Population

variable {Ω : Type*} [Fintype Ω] (p : Population Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ ω, p.mass ω * f ω

theorem mean_const (a : ℝ) : p.mean (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, p.total_mass, one_mul]

theorem mean_add (f g : Ω → ℝ) :
    p.mean (fun ω => f ω + g ω) = p.mean f + p.mean g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) :
    p.mean (fun ω => f ω - g ω) = p.mean f - p.mean g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

variable {Z : Type*} (r : Ω → Z) (z : Z)

def eventMass : ℝ := p.mean (fun ω => if r ω = z then 1 else 0)

/-- The conditional mean on a fiber. Its probability interpretation uses
positive fiber mass. -/
def conditionalMean (f : Ω → ℝ) : ℝ :=
  p.mean (fun ω => if r ω = z then f ω else 0) / p.eventMass r z

theorem conditionalMean_congr {f g : Ω → ℝ} (h : ∀ ω, r ω = z → f ω = g ω) :
    p.conditionalMean r z f = p.conditionalMean r z g := by
  unfold conditionalMean
  congr 2
  funext ω
  by_cases hz : r ω = z
  · simp [hz, h ω hz]
  · simp [hz]

theorem conditionalMean_const (a : ℝ) (h : 0 < p.eventMass r z) :
    p.conditionalMean r z (fun _ => a) = a := by
  unfold conditionalMean
  apply (div_eq_iff (ne_of_gt h)).2
  unfold eventMass mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hz : r ω = z <;> simp [hz, mul_comm]

theorem conditionalMean_add (f g : Ω → ℝ) :
    p.conditionalMean r z (fun ω => f ω + g ω) =
      p.conditionalMean r z f + p.conditionalMean r z g := by
  unfold conditionalMean
  rw [← add_div, ← p.mean_add]
  congr 2
  funext ω
  by_cases hz : r ω = z <;> simp [hz]

variable {Ξ : Type*} [Fintype Ξ] (q : Population Ξ)

/-- Independent latent factors. -/
def product : Population (Ω × Ξ) where
  mass := fun w => p.mass w.1 * q.mass w.2
  nonneg_mass := fun w => mul_nonneg (p.nonneg_mass w.1) (q.nonneg_mass w.2)
  total_mass := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, p.total_mass, q.total_mass]

theorem mean_product (f : Ω → ℝ) (g : Ξ → ℝ) :
    (p.product q).mean (fun w => f w.1 * g w.2) = p.mean f * q.mean g := by
  unfold mean
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [product]
  ring

theorem mean_product_right (g : Ξ → ℝ) :
    (p.product q).mean (fun w => g w.2) = q.mean g := by
  simpa [p.mean_const] using p.mean_product q (fun _ => 1) g

theorem eventMass_product_left :
    (p.product q).eventMass (fun w => r w.1) z = p.eventMass r z := by
  unfold eventMass
  simpa [q.mean_const] using p.mean_product q (fun ω => if r ω = z then 1 else 0) (fun _ => 1)

theorem conditionalMean_product_left (g : Ξ → ℝ) (h : 0 < p.eventMass r z) :
    (p.product q).conditionalMean (fun w => r w.1) z (fun w => g w.2) = q.mean g := by
  unfold conditionalMean
  have eq : (fun w : Ω × Ξ => if r w.1 = z then g w.2 else 0) =
      fun w => (if r w.1 = z then 1 else 0) * g w.2 := by
    funext w
    by_cases hz : r w.1 = z <;> simp [hz]
  rw [eq, p.mean_product q (fun ω => if r ω = z then 1 else 0) g, p.eventMass_product_left]
  change p.eventMass r z * q.mean g / p.eventMass r z = q.mean g
  apply (div_eq_iff (ne_of_gt h)).2
  exact mul_comm _ _

end Population

/-- Both potential post-treatment values and the outcomes under joint
interventions are defined on the same population. -/
structure PotentialOutcomes (Ω Z : Type*) where
  post : Bool → Ω → Z
  controlled : Bool → Z → Ω → ℝ

namespace PotentialOutcomes

variable {Ω Z : Type*} [Fintype Ω] (p : Population Ω) (m : PotentialOutcomes Ω Z)

def natural (t : Bool) (ω : Ω) : ℝ := m.controlled t (m.post t ω) ω

def commonSupport (z : Z) : Prop := ∀ t, 0 < p.eventMass (m.post t) z

def cate : ℝ := p.mean (fun ω => m.natural true ω - m.natural false ω)

def queryContrast (z : Z) : ℝ :=
  p.conditionalMean (m.post true) z (m.natural true) -
    p.conditionalMean (m.post false) z (m.natural false)

def naturalIndirect : ℝ :=
  p.mean (fun ω => m.controlled true (m.post true ω) ω - m.controlled true (m.post false ω) ω)

def naturalDirect : ℝ :=
  p.mean (fun ω => m.controlled true (m.post false ω) ω - m.controlled false (m.post false ω) ω)

def controlledDirect (z : Z) : ℝ :=
  p.mean (fun ω => m.controlled true z ω - m.controlled false z ω)

def interaction (z : Z) : ℝ := m.naturalDirect p - m.controlledDirect p z

def armSelection (t : Bool) (z : Z) : ℝ :=
  p.conditionalMean (m.post t) z (m.natural t) - p.mean (m.controlled t z)

def selection (z : Z) : ℝ := m.armSelection p true z - m.armSelection p false z

def bias (z : Z) : ℝ := m.queryContrast p z - m.cate p

theorem conditionalMean_natural_eq_controlled (t : Bool) (z : Z) :
    p.conditionalMean (m.post t) z (m.natural t) =
      p.conditionalMean (m.post t) z (m.controlled t z) := by
  apply p.conditionalMean_congr
  intro ω hz
  simp [natural, hz]

theorem natural_split : m.cate p = m.naturalDirect p + m.naturalIndirect p := by
  unfold cate naturalDirect naturalIndirect natural
  rw [p.mean_sub, p.mean_sub, p.mean_sub]
  ring

/-- Eq. (2) for the finite version of the Eq. (1) target. The two means
have the arm-specific conditional interpretation on common support. The
algebraic identity also holds with Lean's totalized division at zero mass. -/
theorem bias_decomposition (z : Z) :
    m.bias p z = -m.naturalIndirect p - m.interaction p z + m.selection p z := by
  unfold bias interaction selection armSelection queryContrast controlledDirect
  rw [m.natural_split, p.mean_sub]
  ring

/-- The causal part of C.4. When intervening on the post-treatment
variable leaves the controlled outcome unchanged, only selection contributes
to fixed-query bias. -/
theorem pure_collider_decomposition (z : Z)
    (h : ∀ t z₁ z₂ ω, m.controlled t z₁ ω = m.controlled t z₂ ω) :
    m.naturalIndirect p = 0 ∧ m.interaction p z = 0 ∧ m.bias p z = m.selection p z := by
  have hi : m.naturalIndirect p = 0 := by
    unfold naturalIndirect
    have hzero : (fun ω => m.controlled true (m.post true ω) ω -
        m.controlled true (m.post false ω) ω) = fun _ => 0 := by
      funext ω
      rw [h true (m.post true ω) (m.post false ω) ω, sub_self]
    rw [hzero, p.mean_const]
  have hcd : m.cate p = m.controlledDirect p z := by
    unfold cate controlledDirect natural
    apply congrArg p.mean
    funext ω
    rw [h true (m.post true ω) z ω, h false (m.post false ω) z ω]
  have hint : m.interaction p z = 0 := by
    have hs := m.natural_split p
    rw [hcd, hi] at hs
    unfold interaction
    linarith
  exact ⟨hi, hint, by rw [m.bias_decomposition, hi, hint]; ring⟩

open MeasureTheory

/-- Eq. (2) for any fixed-baseline population measure with integrable
marginal outcomes. `queryMean` supplies the two chosen arm-specific
conditional-mean values at the common query value `z`. -/
theorem bias_decomposition_integral {Ω Z : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : PotentialOutcomes Ω Z) (z : Z) (queryMean : Bool → ℝ)
    (hn : ∀ t, Integrable (m.natural t) μ)
    (hnested : Integrable (fun ω => m.controlled true (m.post false ω) ω) μ)
    (hc : ∀ t, Integrable (m.controlled t z) μ) :
    let cate := ∫ ω, (m.natural true ω - m.natural false ω) ∂μ
    let nie := ∫ ω, (m.natural true ω - m.controlled true (m.post false ω) ω) ∂μ
    let nde := ∫ ω, (m.controlled true (m.post false ω) ω - m.natural false ω) ∂μ
    let cde := ∫ ω, (m.controlled true z ω - m.controlled false z ω) ∂μ
    let armSelection := fun t => queryMean t - ∫ ω, m.controlled t z ω ∂μ
    (queryMean true - queryMean false) - cate =
      -nie - (nde - cde) + (armSelection true - armSelection false) := by
  dsimp only
  rw [integral_sub (hn true) (hn false), integral_sub (hn true) hnested,
    integral_sub hnested (hn false), integral_sub (hc true) (hc false)]
  ring

end PotentialOutcomes

/-- At fixed baseline, PEHE is the root mean squared contrast error over
the distribution of queried post-treatment values. -/
def pehe {Z : Type*} [Fintype Z] (q : Population Z) (error : Z → ℝ) : ℝ :=
  Real.sqrt (q.mean (fun z => (error z) ^ 2))

theorem pehe_of_constant_error {Z : Type*} [Fintype Z] (q : Population Z)
    (error : Z → ℝ) (b : ℝ)
    (h : ∀ z, q.mass z ≠ 0 → error z = b) :
    pehe q error = |b| := by
  unfold pehe
  have eq : q.mean (fun z => (error z) ^ 2) = q.mean (fun _ => b ^ 2) := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : q.mass z = 0
    · simp [hz]
    · simp [h z hz]
  rw [eq, q.mean_const, Real.sqrt_sq_eq_abs]

/-- For a finite query distribution, pointwise convergence on its support
suffices for convergence of PEHE. -/
theorem tendsto_pehe {I Z : Type*} [Fintype Z] {l : Filter I} (q : Population Z)
    (errors : I → Z → ℝ) (target : Z → ℝ)
    (h : ∀ z, q.mass z ≠ 0 → Tendsto (fun i => errors i z) l (𝓝 (target z))) :
    Tendsto (fun i => pehe q (errors i)) l (𝓝 (pehe q target)) := by
  unfold pehe Population.mean
  apply Filter.Tendsto.comp (Real.continuous_sqrt.tendsto _)
  apply tendsto_finsetSum
  intro z _
  by_cases hz : q.mass z = 0
  · simpa [hz] using (tendsto_const_nhds : Tendsto (fun _ : I => (0 : ℝ)) l (𝓝 0))
  · exact ((h z hz).pow 2).const_mul (q.mass z)

/-! ## Additive mediator with independent disturbances -/

def treatmentLevel (t : Bool) : ℝ := if t then 1 else 0

/-- The coefficients of Appendix C.1 in a fixed baseline stratum. -/
structure AdditiveMediator where
  directSlope : ℝ
  outcomeMediationSlope : ℝ
  treatmentMediationSlope : ℝ
  mediatorBaseline : ℝ
  outcomeBaseline : ℝ

namespace AdditiveMediator

variable {M E : Type*} (a : AdditiveMediator) (εM : M → ℝ) (εY : E → ℝ)

def model : PotentialOutcomes (M × E) ℝ where
  post := fun t w => a.treatmentMediationSlope * treatmentLevel t + a.mediatorBaseline + εM w.1
  controlled := fun t z w => a.directSlope * treatmentLevel t + a.outcomeMediationSlope * z +
    a.outcomeBaseline + εY w.2

variable [Fintype M] [Fintype E] (pM : Population M) (pY : Population E)

theorem cate_eq :
    (a.model εM εY).cate (pM.product pY) =
      a.directSlope + a.outcomeMediationSlope * a.treatmentMediationSlope := by
  unfold PotentialOutcomes.cate
  have h : (fun w => (a.model εM εY).natural true w - (a.model εM εY).natural false w) =
      fun _ => a.directSlope + a.outcomeMediationSlope * a.treatmentMediationSlope := by
    funext w
    simp [PotentialOutcomes.natural, model, treatmentLevel]
    ring
  rw [h, Population.mean_const]

theorem naturalIndirect_eq :
    (a.model εM εY).naturalIndirect (pM.product pY) =
      a.outcomeMediationSlope * a.treatmentMediationSlope := by
  unfold PotentialOutcomes.naturalIndirect
  have h : (fun w => (a.model εM εY).controlled true ((a.model εM εY).post true w) w -
      (a.model εM εY).controlled true ((a.model εM εY).post false w) w) =
      fun _ => a.outcomeMediationSlope * a.treatmentMediationSlope := by
    funext w
    simp [model, treatmentLevel]
    ring
  rw [h, Population.mean_const]

theorem controlledDirect_eq (z : ℝ) :
    (a.model εM εY).controlledDirect (pM.product pY) z = a.directSlope := by
  unfold PotentialOutcomes.controlledDirect
  have h : (fun w => (a.model εM εY).controlled true z w -
        (a.model εM εY).controlled false z w) = fun _ => a.directSlope := by
    funext w
    simp [model, treatmentLevel]
  rw [h, Population.mean_const]

theorem conditional_mean_eq (t : Bool) (z : ℝ)
    (h : (a.model εM εY).commonSupport (pM.product pY) z) :
    (pM.product pY).conditionalMean ((a.model εM εY).post t) z ((a.model εM εY).natural t) =
      a.directSlope * treatmentLevel t + a.outcomeMediationSlope * z + a.outcomeBaseline +
        pY.mean εY := by
  rw [PotentialOutcomes.conditionalMean_natural_eq_controlled]
  let r : M → ℝ := fun m => a.treatmentMediationSlope * treatmentLevel t + a.mediatorBaseline + εM m
  let b : ℝ := a.directSlope * treatmentLevel t + a.outcomeMediationSlope * z + a.outcomeBaseline
  have hM : 0 < pM.eventMass r z := by
    rw [← pM.eventMass_product_left r z pY]
    exact h t
  have hProduct : 0 < (pM.product pY).eventMass (fun w => r w.1) z := h t
  change (pM.product pY).conditionalMean (fun w => r w.1) z (fun w => b + εY w.2) = b + pY.mean εY
  rw [Population.conditionalMean_add,
    Population.conditionalMean_const (pM.product pY) (fun w => r w.1) z b hProduct,
    pM.conditionalMean_product_left r z pY εY hM]

/-- Corollary C.3 with the outcome disturbance independent of the mediator
disturbance under the fixed baseline population. Its mean cancels. -/
theorem mediator_corollary (z : ℝ)
    (h : (a.model εM εY).commonSupport (pM.product pY) z) :
    (a.model εM εY).queryContrast (pM.product pY) z = a.directSlope ∧
      (a.model εM εY).interaction (pM.product pY) z = 0 ∧
      (a.model εM εY).selection (pM.product pY) z = 0 ∧
      (a.model εM εY).bias (pM.product pY) z =
        -(a.outcomeMediationSlope * a.treatmentMediationSlope) := by
  have query : (a.model εM εY).queryContrast (pM.product pY) z = a.directSlope := by
    unfold PotentialOutcomes.queryContrast
    rw [a.conditional_mean_eq εM εY pM pY true z h, a.conditional_mean_eq εM εY pM pY false z h]
    simp [treatmentLevel]
  have interaction : (a.model εM εY).interaction (pM.product pY) z = 0 := by
    have split := (a.model εM εY).natural_split (pM.product pY)
    rw [a.cate_eq εM εY pM pY, a.naturalIndirect_eq εM εY pM pY] at split
    unfold PotentialOutcomes.interaction
    rw [a.controlledDirect_eq εM εY pM pY]
    linarith
  have bias : (a.model εM εY).bias (pM.product pY) z =
      -(a.outcomeMediationSlope * a.treatmentMediationSlope) := by
    unfold PotentialOutcomes.bias
    rw [query, a.cate_eq εM εY pM pY]
    ring
  have selection := (a.model εM εY).bias_decomposition (pM.product pY) z
  rw [bias, interaction, a.naturalIndirect_eq εM εY pM pY] at selection
  exact ⟨query, interaction, by linarith, bias⟩

/-- Proposition C.5 at the ideal query target. Each value carrying query
mass must be supported under both treatment arms. -/
theorem mediator_pehe {Z : Type*} [Fintype Z] (q : Population Z) (queryValue : Z → ℝ)
    (h : ∀ z, q.mass z ≠ 0 → (a.model εM εY).commonSupport (pM.product pY) (queryValue z)) :
    pehe q (fun z => (a.model εM εY).bias (pM.product pY) (queryValue z)) =
      |a.outcomeMediationSlope * a.treatmentMediationSlope| := by
  rw [pehe_of_constant_error q _ (-(a.outcomeMediationSlope * a.treatmentMediationSlope))
    (fun z hz => (a.mediator_corollary εM εY pM pY (queryValue z) (h z hz)).2.2.2)]
  exact abs_neg _

/-- The limit in C.5 under pointwise convergence to the paper's query target
on a finite query population. -/
theorem mediator_pehe_limit {I Z : Type*} [Fintype Z] {l : Filter I}
    (q : Population Z) (queryValue : Z → ℝ) (estimate : I → Z → ℝ)
    (hs : ∀ z, q.mass z ≠ 0 → (a.model εM εY).commonSupport (pM.product pY) (queryValue z))
    (hl : ∀ z, q.mass z ≠ 0 → Tendsto (fun i => estimate i z) l
      (𝓝 ((a.model εM εY).queryContrast (pM.product pY) (queryValue z)))) :
    Tendsto (fun i => pehe q (fun z => estimate i z - (a.model εM εY).cate (pM.product pY))) l
      (𝓝 |a.outcomeMediationSlope * a.treatmentMediationSlope|) := by
  rw [← a.mediator_pehe εM εY pM pY q queryValue hs]
  exact tendsto_pehe q _ _ (fun z hz => (hl z hz).sub tendsto_const_nhds)

end AdditiveMediator

/-! ## Collider contrast from the Gaussian regression means -/

/-- Parameters of the fixed-stratum collider conditional means in C.4. -/
structure AffineCollider where
  effect : ℝ
  treatmentToCollider : ℝ
  outcomeToCollider : ℝ
  outcomeBaseline : ℝ
  colliderBaseline : ℝ
  outcomeVariance : ℝ
  colliderNoiseVariance : ℝ
  outcomeVariance_nonneg : 0 ≤ outcomeVariance
  colliderNoiseVariance_pos : 0 < colliderNoiseVariance

namespace AffineCollider

variable (a : AffineCollider)

def outcomeMean (t : Bool) : ℝ := a.effect * treatmentLevel t + a.outcomeBaseline

def colliderMean (t : Bool) : ℝ :=
  a.treatmentToCollider * treatmentLevel t + a.outcomeToCollider * a.outcomeMean t +
    a.colliderBaseline

def regressionSlope : ℝ :=
  a.outcomeToCollider * a.outcomeVariance /
    (a.outcomeToCollider ^ 2 * a.outcomeVariance + a.colliderNoiseVariance)

theorem regression_denominator_pos :
    0 < a.outcomeToCollider ^ 2 * a.outcomeVariance + a.colliderNoiseVariance :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg _) a.outcomeVariance_nonneg) a.colliderNoiseVariance_pos

def marginalContrast : ℝ := a.outcomeMean true - a.outcomeMean false

def fixedQueryContrast (conditionalMean : Bool → ℝ → ℝ) (z : ℝ) : ℝ :=
  conditionalMean true z - conditionalMean false z

def selectionShift : ℝ :=
  a.regressionSlope * (a.treatmentToCollider + a.outcomeToCollider * a.effect)

/-- Algebraic part of Corollary C.4. The supplied arm-specific conditional
means satisfy the Gaussian regression identity at the query value. -/
theorem collider_corollary (conditionalMean : Bool → ℝ → ℝ) (z : ℝ)
    (h : ∀ t, conditionalMean t z =
      a.outcomeMean t + a.regressionSlope * (z - a.colliderMean t)) :
    a.marginalContrast = a.effect ∧
      fixedQueryContrast conditionalMean z = a.effect - a.selectionShift ∧
      fixedQueryContrast conditionalMean z - a.marginalContrast = -a.selectionShift := by
  have hm : a.marginalContrast = a.effect := by
    simp [marginalContrast, outcomeMean, treatmentLevel]
  have hq : fixedQueryContrast conditionalMean z = a.effect - a.selectionShift := by
    unfold fixedQueryContrast
    rw [h true, h false]
    simp [outcomeMean, colliderMean, selectionShift, treatmentLevel]
    ring
  exact ⟨hm, hq, by rw [hq, hm]; ring⟩

/-- Proposition C.6 after imposing the Gaussian regression formula on each
query carrying mass. The resulting PEHE is an exact value at the target. -/
theorem collider_pehe {Z : Type*} [Fintype Z] (q : Population Z) (queryValue : Z → ℝ)
    (conditionalMean : Bool → ℝ → ℝ)
    (h : ∀ z, q.mass z ≠ 0 → ∀ t,
      conditionalMean t (queryValue z) =
        a.outcomeMean t + a.regressionSlope * (queryValue z - a.colliderMean t)) :
    pehe q (fun z => fixedQueryContrast conditionalMean (queryValue z) - a.marginalContrast) =
      |a.selectionShift| := by
  rw [pehe_of_constant_error q _ (-a.selectionShift)
    (fun z hz => (a.collider_corollary conditionalMean (queryValue z) (h z hz)).2.2)]
  exact abs_neg _

/-- The limit in C.6 under pointwise convergence to the affine query target
on a finite query population. -/
theorem collider_pehe_limit {I Z : Type*} [Fintype Z] {l : Filter I}
    (q : Population Z) (queryValue : Z → ℝ) (conditionalMean : Bool → ℝ → ℝ)
    (estimate : I → Z → ℝ)
    (hm : ∀ z, q.mass z ≠ 0 → ∀ t,
      conditionalMean t (queryValue z) =
        a.outcomeMean t + a.regressionSlope * (queryValue z - a.colliderMean t))
    (hl : ∀ z, q.mass z ≠ 0 → Tendsto (fun i => estimate i z) l
      (𝓝 (fixedQueryContrast conditionalMean (queryValue z)))) :
    Tendsto (fun i => pehe q (fun z => estimate i z - a.marginalContrast)) l
      (𝓝 |a.selectionShift|) := by
  rw [← a.collider_pehe q queryValue conditionalMean hm]
  exact tendsto_pehe q _ _ (fun z hz => (hl z hz).sub tendsto_const_nhds)

end AffineCollider

/-! ## An affected post-treatment value with zero bias -/

def fairBoolPopulation : Population Bool where
  mass := fun _ => 1 / 2
  nonneg_mass := fun _ => by norm_num
  total_mass := by norm_num [Fintype.sum_bool]

def switchingMediator : PotentialOutcomes Bool Bool where
  post := fun t u => if t then !u else u
  controlled := fun t z _ => treatmentLevel t + treatmentLevel z

/-- Treatment changes the mediator at every unit and the mediator changes
the controlled outcome. The population mediator shift cancels and the
fixed-query contrast is unbiased at each commonly supported value. -/
theorem switching_mediator_zero_bias :
    (∀ u, switchingMediator.post true u ≠ switchingMediator.post false u) ∧
    (∀ t u, switchingMediator.controlled t true u ≠ switchingMediator.controlled t false u) ∧
    (∀ z, switchingMediator.commonSupport fairBoolPopulation z) ∧
    (∀ z, switchingMediator.bias fairBoolPopulation z = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    cases u <;> decide
  · intro t u
    cases t <;> norm_num [switchingMediator, treatmentLevel]
  · intro z t
    cases z <;> cases t <;>
      norm_num [Population.eventMass, Population.mean, fairBoolPopulation, Fintype.sum_bool,
        switchingMediator]
  · intro z
    cases z <;>
      norm_num [PotentialOutcomes.bias, PotentialOutcomes.queryContrast, PotentialOutcomes.cate,
        PotentialOutcomes.natural, Population.conditionalMean, Population.eventMass, Population.mean,
        fairBoolPopulation, Fintype.sum_bool, switchingMediator, treatmentLevel]

end

end OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMPostTreatment
