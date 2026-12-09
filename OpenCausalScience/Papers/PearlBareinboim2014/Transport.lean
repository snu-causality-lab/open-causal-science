module
public import OpenCausalScience.Papers.BoekenEtAl2024.DomainPivot
public import OpenCausalScience.Papers.Pearl1995.InterventionKernels
public import OpenCausalScience.Papers.Pearl1995.RuleOneKernels
public import OpenCausalScience.Papers.LauritzenEtAl1990.FiniteKernelLaw
public import OpenCausalScience.Probability.ConditionalIndependence

/-! # Transport across supported strata in finite interventional laws

Pearl and Bareinboim, Statistical Science 29(4), pp. 579–595 (2014).
Theorem 2 deletes the domain value from a supported conditional in the
common law of the selected treatment intervention. Corollary 1 sums that
conditional against the target's observational distribution of observed
pretreatment covariates. Source:
https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf#page=11
-/

namespace OpenCausalScience.Papers.PearlBareinboim2014.Transport

open Probability Probability.FiniteLaw Probability.FiniteSummation
open BoekenEtAl2024.DomainPivot

@[expose] public section

variable {Ω S Z Y : Type} [DecidableEq S] [DecidableEq Z] [DecidableEq Y]

local infixr:60 " ∩ₑ " => andEvent

/-- A common finite law in a fixed intervention arm, with readouts for
the domain, observed stratum, and outcome. Conditioning on the domain
selects the source or target interventional law. -/
structure Arm (Ω S Z Y : Type) where
  law : FiniteLaw Ω
  domain : Ω → S
  covariate : Ω → Z
  outcome : Ω → Y

namespace Arm

variable (arm : Arm Ω S Z Y)

def stratum (s : S) (z : Z) : Ω → Bool :=
  valueEvent arm.covariate z ∩ₑ valueEvent arm.domain s

def stratumResponse (s : S) (z : Z) (y : Y) : Rat :=
  arm.law.mass (arm.stratum s z ∩ₑ valueEvent arm.outcome y) /
    arm.law.mass (arm.stratum s z)

omit [DecidableEq Z] in
/-- The target interventional outcome in the fixed arm, averaged over strata. -/
def response (s : S) (y : Y) : Rat :=
  arm.law.mass (valueEvent arm.domain s ∩ₑ valueEvent arm.outcome y) /
    arm.law.mass (valueEvent arm.domain s)

/-- The joint table retains the domain mass. All responses are ratios
within that domain, so its common scale cancels. -/
def joint (s : S) : Joint Unit Y Z :=
  fun _ z y => arm.law.mass (arm.stratum s z ∩ₑ valueEvent arm.outcome y)

/-- Domain deletion on each supported stratum, expressed through the
conditional independence of the domain and outcome. -/
theorem stratum_response_of_independent_given
    (independent : arm.law.IndependentGiven arm.outcome arm.domain arm.covariate)
    (s : S) (z : Z) (y : Y) (supported : arm.law.mass (arm.stratum s z) ≠ 0) :
    arm.stratumResponse s z y =
      arm.law.mass (valueEvent arm.covariate z ∩ₑ valueEvent arm.outcome y) /
        arm.law.mass (valueEvent arm.covariate z) := by
  let stratum := valueEvent arm.covariate z
  let domain := valueEvent arm.domain s
  let outcome := valueEvent arm.outcome y
  have baseSupport : arm.law.mass stratum ≠ 0 := by
    intro zero
    exact supported (arm.law.mass_and_eq_zero domain zero)
  have cross := independent z (fun o => decide (o = y)) (fun s' => decide (s' = s))
  change arm.law.mass (stratum ∩ₑ outcome ∩ₑ domain) * arm.law.mass stratum =
    arm.law.mass (stratum ∩ₑ outcome) * arm.law.mass (stratum ∩ₑ domain) at cross
  rw [and_event_comm outcome domain, ← and_event_assoc] at cross
  change arm.law.mass ((stratum ∩ₑ domain) ∩ₑ outcome) /
    arm.law.mass (stratum ∩ₑ domain) =
      arm.law.mass (stratum ∩ₑ outcome) / arm.law.mass stratum
  exact Pearl1995.RuleOneKernels.ratio_eq_of_cross_product supported baseSupport cross

theorem stratum_invariance_of_independent_given
    (independent : arm.law.IndependentGiven arm.outcome arm.domain arm.covariate)
    (source target : S) (z : Z) (y : Y)
    (sourceSupport : arm.law.mass (arm.stratum source z) ≠ 0)
    (targetSupport : arm.law.mass (arm.stratum target z) ≠ 0) :
    arm.stratumResponse source z y = arm.stratumResponse target z y :=
  (arm.stratum_response_of_independent_given independent source z y sourceSupport).trans
    (arm.stratum_response_of_independent_given independent target z y targetSupport).symm

theorem pivot_mass_joint (outcomes : List Y) (unique : outcomes.Nodup)
    (exhaustive : ∀ a ∈ arm.law.atoms, arm.outcome a ∈ outcomes) (s : S) (z : Z) :
    pivotMass outcomes (arm.joint s) () z = arm.law.mass (arm.stratum s z) :=
  arm.law.mass_sum_value arm.outcome outcomes unique exhaustive (arm.stratum s z)

omit [DecidableEq Y] in
theorem sum_stratum_mass (strata : List Z) (unique : strata.Nodup)
    (exhaustive : ∀ a ∈ arm.law.atoms, arm.covariate a ∈ strata) (s : S) :
    sumOver strata (fun z => arm.law.mass (arm.stratum s z)) =
      arm.law.mass (valueEvent arm.domain s) := by
  have partition := arm.law.mass_sum_value arm.covariate strata unique exhaustive
    (valueEvent arm.domain s)
  rw [← partition]
  apply sum_congr
  intro z _
  unfold Arm.stratum
  rw [and_event_comm]

/-- The distribution of the covariate within a domain in this law. -/
def covariateWeight (s : S) (z : Z) : Rat :=
  arm.law.mass (arm.stratum s z) / arm.law.mass (valueEvent arm.domain s)

theorem pivot_mean_joint (outcomes : List Y) (unique : outcomes.Nodup)
    (exhaustive : ∀ a ∈ arm.law.atoms, arm.outcome a ∈ outcomes)
    (payoff : Y → Rat) (s : S) (z : Z) :
    pivotMean outcomes payoff (arm.joint s) () z =
      sumOver outcomes (fun y => arm.stratumResponse s z y * payoff y) := by
  unfold pivotMean pivotMoment
  rw [arm.pivot_mass_joint outcomes unique exhaustive, Rat.div_def, ← sum_mul_right]
  apply sum_congr
  intro y _
  unfold joint stratumResponse
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm (payoff y)]

/-- The finite weighting step in Corollary 1. The graph supplies stratum
invariance via Rule 1. The equality below keeps source overlap explicit
and allows arbitrary payoff functions, including a point indicator. -/
theorem weighted_transport_of_stratum_invariance
    (strata : List Z) (outcomes : List Y)
    (strataUnique : strata.Nodup) (outcomesUnique : outcomes.Nodup)
    (strataComplete : ∀ a ∈ arm.law.atoms, arm.covariate a ∈ strata)
    (outcomesComplete : ∀ a ∈ arm.law.atoms, arm.outcome a ∈ outcomes)
    (source target : S) (payoff : Y → Rat)
    (targetDomainSupport : arm.law.mass (valueEvent arm.domain target) ≠ 0)
    (coverage : ∀ z ∈ strata, arm.law.mass (arm.stratum target z) ≠ 0 →
      arm.law.mass (arm.stratum source z) ≠ 0)
    (invariant : ∀ z ∈ strata, arm.law.mass (arm.stratum source z) ≠ 0 →
      arm.law.mass (arm.stratum target z) ≠ 0 → ∀ y,
        arm.stratumResponse source z y = arm.stratumResponse target z y) :
    (sumOver strata fun z =>
      pivotMean outcomes payoff (arm.joint source) () z *
        arm.covariateWeight target z) =
      targetMean strata outcomes payoff (arm.joint target) () := by
  have pivot := arm.pivot_mass_joint outcomes outcomesUnique outcomesComplete
  have weightsTotal :
      sumOver strata (pivotMass outcomes (arm.joint target) ()) =
        arm.law.mass (valueEvent arm.domain target) :=
    (sum_congr strata _ _ fun z _ => pivot target z).trans
      (arm.sum_stratum_mass strata strataUnique strataComplete target)
  have positive : ∀ z ∈ strata, ∀ y ∈ outcomes, 0 ≤ arm.joint target () z y :=
    fun z _ y _ => arm.law.mass_nonnegative (arm.stratum target z ∩ₑ valueEvent arm.outcome y)
  have support : ∀ z ∈ strata,
      pivotMass outcomes (arm.joint target) () z ≠ 0 →
        pivotMass outcomes (arm.joint source) () z ≠ 0 := by
    intro z present supported
    rw [pivot] at supported ⊢
    exact coverage z present supported
  have localMeans : ∀ z ∈ strata,
      pivotMass outcomes (arm.joint source) () z ≠ 0 →
        pivotMass outcomes (arm.joint target) () z ≠ 0 →
        pivotMean outcomes payoff (arm.joint source) () z =
          pivotMean outcomes payoff (arm.joint target) () z := by
    intro z present src tgt
    rw [pivot] at src tgt
    rw [arm.pivot_mean_joint outcomes outcomesUnique outcomesComplete,
      arm.pivot_mean_joint outcomes outcomesUnique outcomesComplete]
    apply sum_congr
    intro y _
    rw [invariant z present src tgt y]
  rw [← transported_mean_eq strata outcomes payoff (arm.joint source) (arm.joint target) ()
    positive (weightsTotal ▸ targetDomainSupport) support localMeans]
  unfold transportedMean
  rw [weightsTotal, Rat.div_def, ← sum_mul_right]
  apply sum_congr
  intro z _
  rw [covariateWeight, pivot, Rat.div_def, Rat.mul_assoc]

def pointIndicator (y value : Y) : Rat := if value = y then 1 else 0

private theorem sum_point_indicator (outcomes : List Y) (unique : outcomes.Nodup)
    (mass : Y → Rat) (y : Y) :
    sumOver outcomes (fun value => mass value * pointIndicator y value) =
      if y ∈ outcomes then mass y else 0 := by
  induction outcomes with
  | nil => rfl
  | cons value rest ih =>
    obtain ⟨absent, restUnique⟩ := List.nodup_cons.mp unique
    by_cases equal : value = y
    · subst value
      simp [sumOver, pointIndicator, absent] at ih ⊢
      rw [ih restUnique, Rat.add_zero]
    · have reverse : y ≠ value := Ne.symm equal
      simp [sumOver, pointIndicator, equal, reverse, Rat.zero_add] at ih ⊢
      exact ih restUnique

theorem point_pivot_mean (outcomes : List Y) (unique : outcomes.Nodup)
    (exhaustive : ∀ a ∈ arm.law.atoms, arm.outcome a ∈ outcomes)
    (s : S) (z : Z) (y : Y) (member : y ∈ outcomes) :
    pivotMean outcomes (pointIndicator y) (arm.joint s) () z = arm.stratumResponse s z y := by
  rw [arm.pivot_mean_joint outcomes unique exhaustive, sum_point_indicator _ unique]
  simp [member]

theorem point_target_mean (strata : List Z) (outcomes : List Y)
    (strataUnique : strata.Nodup) (outcomesUnique : outcomes.Nodup)
    (strataComplete : ∀ a ∈ arm.law.atoms, arm.covariate a ∈ strata)
    (outcomesComplete : ∀ a ∈ arm.law.atoms, arm.outcome a ∈ outcomes)
    (s : S) (y : Y) (member : y ∈ outcomes) :
    targetMean strata outcomes (pointIndicator y) (arm.joint s) () = arm.response s y := by
  unfold targetMean
  have denominator :=
    (sum_congr strata _ _ fun z _ => arm.pivot_mass_joint outcomes outcomesUnique
      outcomesComplete s z).trans (arm.sum_stratum_mass strata strataUnique strataComplete s)
  have numerator :
      sumOver strata (fun z => pivotMoment outcomes (pointIndicator y) (arm.joint s) () z) =
        arm.law.mass (valueEvent arm.domain s ∩ₑ valueEvent arm.outcome y) := by
    let event := valueEvent arm.domain s ∩ₑ valueEvent arm.outcome y
    have partition := arm.law.mass_sum_value arm.covariate strata strataUnique strataComplete event
    rw [← partition]
    apply sum_congr
    intro z _
    unfold pivotMoment
    rw [sum_point_indicator _ outcomesUnique]
    simp only [member, ↓reduceIte]
    unfold joint stratum event
    rw [and_event_comm (valueEvent arm.covariate z) (valueEvent arm.domain s), and_event_rotate]
  rw [numerator, denominator, response]

theorem transport_outcome_of_independent_given
    (independent : arm.law.IndependentGiven arm.outcome arm.domain arm.covariate)
    (strata : List Z) (outcomes : List Y)
    (strataUnique : strata.Nodup) (outcomesUnique : outcomes.Nodup)
    (strataComplete : ∀ a ∈ arm.law.atoms, arm.covariate a ∈ strata)
    (outcomesComplete : ∀ a ∈ arm.law.atoms, arm.outcome a ∈ outcomes)
    (source target : S) (y : Y) (member : y ∈ outcomes)
    (targetDomainSupport : arm.law.mass (valueEvent arm.domain target) ≠ 0)
    (coverage : ∀ z ∈ strata, arm.law.mass (arm.stratum target z) ≠ 0 →
      arm.law.mass (arm.stratum source z) ≠ 0) :
    (sumOver strata fun z => arm.stratumResponse source z y *
        arm.covariateWeight target z) =
      arm.response target y := by
  rw [← arm.point_target_mean strata outcomes strataUnique outcomesUnique strataComplete
      outcomesComplete target y member,
    ← arm.weighted_transport_of_stratum_invariance strata outcomes strataUnique outcomesUnique
      strataComplete outcomesComplete source target
      (pointIndicator y) targetDomainSupport coverage (fun z _ src tgt value =>
        arm.stratum_invariance_of_independent_given independent source target z value src tgt)]
  apply sum_congr
  intro z _
  rw [arm.point_pivot_mean outcomes outcomesUnique outcomesComplete source z y member]

end Arm

section KernelSelectionDiagram

open Moralization
open LauritzenEtAl1990.KernelElimination (Kernels State)
open LauritzenEtAl1990.FiniteKernelLaw (kernelLaw)
open Pearl1995.RuleOneKernels (ReadsOnly evidenceEvent kernelLaw_independent_at)

variable {n : Nat} {A : Type} {G : DAG n} {states : List A}

/-- Selection-diagram readouts on the explicit postintervention DAG.
An evidence assignment represents each supported covariate stratum.
The assignment can also specify the treatment coordinates fixed by the
intervention. -/
structure KernelQuery (Q : Query G) (A S Z Y : Type) where
  domain : State n A → S
  covariate : State n A → Z
  outcome : State n A → Y
  evidence : Z → State n A
  outcomeReads : ReadsOnly Q.left outcome
  domainReads : ReadsOnly Q.right domain
  outcomeOutside : ∀ v, Q.left v = true → Q.condition.member v = false
  domainOutside : ∀ v, Q.right v = true → Q.condition.member v = false

namespace KernelQuery

variable {Q : Query G} (query : KernelQuery Q A S Z Y)
variable (K : Kernels G states) (fixed : State n A) (nonnegative : ∀ v x, 0 ≤ K.value v x)

def arm : Arm (State n A) S Z Y :=
  ⟨kernelLaw K fixed nonnegative, query.domain, query.covariate, query.outcome⟩

variable [DecidableEq A]

/-- Covariate labels represent coordinate evidence on the support of the
postintervention law. Only positive-mass strata need a valid evidence row. -/
def RepresentsEvidence : Prop :=
  ∀ z, (query.arm K fixed nonnegative).law.mass (valueEvent query.covariate z) ≠ 0 →
    (∀ v, Q.condition.member v = true → query.evidence z v ∈ states) ∧
    ∀ a ∈ (query.arm K fixed nonnegative).law.atoms,
      (query.arm K fixed nonnegative).law.weight a ≠ 0 →
      valueEvent query.covariate z a = evidenceEvent Q (query.evidence z) a

omit [DecidableEq S] [DecidableEq Y] in
theorem independent_given (unique : states.Nodup)
    (representation : query.RepresentsEvidence K fixed nonnegative)
    (separated : ¬ Q.DConnection) :
    (query.arm K fixed nonnegative).law.IndependentGiven query.outcome query.domain
      query.covariate := by
  intro z
  let law := (query.arm K fixed nonnegative).law
  let covariate := valueEvent query.covariate z
  let evidence := evidenceEvent Q (query.evidence z)
  by_cases zero : law.mass covariate = 0
  · exact law.independent_at_zero zero query.outcome query.domain
  obtain ⟨valid, agree⟩ := representation z zero
  have massEq (event : State n A → Bool) :
      law.mass (covariate ∩ₑ event) = law.mass (evidence ∩ₑ event) := by
    apply Probability.FiniteMass.mass_congr_on_support
    intro a member supported
    exact congrArg (fun value => value && event a) (agree a member supported)
  have baseEq : law.mass covariate = law.mass evidence :=
    Probability.FiniteMass.mass_congr_on_support law.atoms law.weight agree
  intro p q
  change law.mass (covariate ∩ₑ (p ∘ query.outcome) ∩ₑ (q ∘ query.domain)) * law.mass covariate =
    law.mass (covariate ∩ₑ (p ∘ query.outcome)) * law.mass (covariate ∩ₑ (q ∘ query.domain))
  rw [massEq, baseEq, massEq, massEq]
  exact kernelLaw_independent_at Q K fixed (query.evidence z) nonnegative unique valid
    query.outcome query.domain query.outcomeReads query.domainReads
    query.outcomeOutside query.domainOutside separated p q

/-- Supported direct transport in a finite normalized recursive model of
the explicit latent DAG. Separation implies the stratum equality. -/
theorem stratum_transport (unique : states.Nodup)
    (representation : query.RepresentsEvidence K fixed nonnegative)
    (separated : ¬ Q.DConnection)
    (source target : S) (z : Z) (y : Y)
    (sourceSupport : (query.arm K fixed nonnegative).law.mass
      ((query.arm K fixed nonnegative).stratum source z) ≠ 0)
    (targetSupport : (query.arm K fixed nonnegative).law.mass
      ((query.arm K fixed nonnegative).stratum target z) ≠ 0) :
    (query.arm K fixed nonnegative).stratumResponse source z y =
      (query.arm K fixed nonnegative).stratumResponse target z y :=
  (query.arm K fixed nonnegative).stratum_invariance_of_independent_given
    (query.independent_given K fixed nonnegative unique representation separated)
    source target z y sourceSupport targetSupport

/-- Transport with the target arm covariate weights. The atomic
transport theorem replaces these with observed pretreatment weights. -/
theorem transport_outcome (unique : states.Nodup)
    (representation : query.RepresentsEvidence K fixed nonnegative)
    (separated : ¬ Q.DConnection)
    (strata : List Z) (outcomes : List Y)
    (strataUnique : strata.Nodup) (outcomesUnique : outcomes.Nodup)
    (strataComplete : ∀ a ∈ (query.arm K fixed nonnegative).law.atoms, query.covariate a ∈ strata)
    (outcomesComplete : ∀ a ∈ (query.arm K fixed nonnegative).law.atoms, query.outcome a ∈ outcomes)
    (source target : S) (y : Y) (member : y ∈ outcomes)
    (targetDomainSupport : (query.arm K fixed nonnegative).law.mass (valueEvent query.domain target) ≠ 0)
    (coverage : ∀ z ∈ strata, (query.arm K fixed nonnegative).law.mass
        ((query.arm K fixed nonnegative).stratum target z) ≠ 0 →
      (query.arm K fixed nonnegative).law.mass ((query.arm K fixed nonnegative).stratum source z) ≠ 0) :
    (sumOver strata fun z => (query.arm K fixed nonnegative).stratumResponse source z y *
        (query.arm K fixed nonnegative).covariateWeight target z) =
      (query.arm K fixed nonnegative).response target y :=
  (query.arm K fixed nonnegative).transport_outcome_of_independent_given
    (query.independent_given K fixed nonnegative unique representation separated)
    strata outcomes strataUnique outcomesUnique strataComplete outcomesComplete
    source target y member targetDomainSupport coverage

end KernelQuery

end KernelSelectionDiagram

section AtomicTransport

open Moralization
open HauserBuhlmann2012.InterventionalEquivalence (cutIncoming)
open LauritzenEtAl1990.KernelElimination (Kernels State)
open LauritzenEtAl1990.FiniteKernelLaw (kernelLaw)
open Pearl1995.InterventionKernels
open Pearl1995.RuleOneKernels (ReadsOnly)

variable {n : Nat} {A : Type} [DecidableEq A] {G : DAG n} {states : List A}
variable {action : Fin n → Bool} {Q : Query (cutIncoming G action)}

namespace KernelQuery

variable (query : KernelQuery Q A S Z Y) (K : Kernels G states) (fixed setting : State n A)
variable (nonnegative : ∀ v x, 0 ≤ K.value v x) (unique : states.Nodup)
variable (validAction : ∀ v, action v = true → setting v ∈ states)

def observationalArm : Arm (State n A) S Z Y :=
  ⟨kernelLaw K fixed nonnegative, query.domain, query.covariate, query.outcome⟩

def interventionalArm : Arm (State n A) S Z Y :=
  query.arm (interventionKernels K action setting unique validAction) fixed
    (intervention_nonnegative K action setting unique validAction nonnegative)

omit [DecidableEq Y] in
/-- The joint covariate-domain mass and the domain mass are both
unchanged by the action on a disjoint ancestral set. Their ratio
is therefore the observational target covariate weight. -/
theorem atomic_observed_weight_eq
    (keep : Fin n → Bool)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (untouched : ∀ v, keep v = true → action v = false)
    (covariateReads : ReadsOnly keep query.covariate) (domainReads : ReadsOnly keep query.domain)
    (s : S) (z : Z) :
    (query.interventionalArm K fixed setting nonnegative unique validAction).covariateWeight s z =
    (query.observationalArm K fixed nonnegative).covariateWeight s z := by
  have strataReads : ReadsOnly keep
      (valueEvent query.covariate z ∩ₑ valueEvent query.domain s) := by
    intro a b agree
    simp only [andEvent, valueEvent, covariateReads a b agree, domainReads a b agree]
  have domainEventReads : ReadsOnly keep (valueEvent query.domain s) := by
    intro a b agree
    simp only [valueEvent, domainReads a b agree]
  have joint := intervention_ancestral_event_mass K action setting fixed unique validAction
    nonnegative keep _ ancestral untouched strataReads
  have domain := intervention_ancestral_event_mass K action setting fixed unique validAction
    nonnegative keep _ ancestral untouched domainEventReads
  simp only [Arm.covariateWeight, Arm.stratum, interventionalArm, observationalArm, arm]
  rw [joint, domain]

/-- Equation (3.1) with source interventional responses and target
observational weights, directly from the original normalized kernels
and their atomic intervention on a selection diagram. -/
theorem atomic_transport_outcome
    (representation : query.RepresentsEvidence
      (interventionKernels K action setting unique validAction) fixed
      (intervention_nonnegative K action setting unique validAction nonnegative))
    (separated : ¬ Q.DConnection)
    (keep : Fin n → Bool)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (untouched : ∀ v, keep v = true → action v = false)
    (covariateReads : ReadsOnly keep query.covariate) (domainReads : ReadsOnly keep query.domain)
    (strata : List Z) (outcomes : List Y)
    (strataUnique : strata.Nodup) (outcomesUnique : outcomes.Nodup)
    (strataComplete : ∀ a ∈ (query.interventionalArm K fixed setting nonnegative unique validAction).law.atoms,
      query.covariate a ∈ strata)
    (outcomesComplete : ∀ a ∈ (query.interventionalArm K fixed setting nonnegative unique validAction).law.atoms,
      query.outcome a ∈ outcomes)
    (source target : S) (y : Y) (member : y ∈ outcomes)
    (targetDomainSupport : (query.interventionalArm K fixed setting nonnegative unique validAction).law.mass
      (valueEvent query.domain target) ≠ 0)
    (coverage : let arm := query.interventionalArm K fixed setting nonnegative unique validAction
      ∀ z ∈ strata, arm.law.mass (arm.stratum target z) ≠ 0 → arm.law.mass (arm.stratum source z) ≠ 0) :
    let arm := query.interventionalArm K fixed setting nonnegative unique validAction
    (sumOver strata fun z => arm.stratumResponse source z y *
        (query.observationalArm K fixed nonnegative).covariateWeight target z) =
      arm.response target y := by
  let doK := interventionKernels K action setting unique validAction
  let doNonnegative := intervention_nonnegative K action setting unique validAction nonnegative
  change (sumOver strata fun z => (query.arm doK fixed doNonnegative).stratumResponse source z y *
        (query.observationalArm K fixed nonnegative).covariateWeight target z) =
      (query.arm doK fixed doNonnegative).response target y
  rw [← query.transport_outcome doK fixed doNonnegative unique representation separated
    strata outcomes strataUnique outcomesUnique strataComplete outcomesComplete
    source target y member targetDomainSupport coverage]
  apply sum_congr
  intro z _
  exact congrArg ((query.arm doK fixed doNonnegative).stratumResponse source z y * ·)
    (query.atomic_observed_weight_eq K fixed setting nonnegative unique validAction
      keep ancestral untouched covariateReads domainReads target z).symm

end KernelQuery

end AtomicTransport


end

end OpenCausalScience.Papers.PearlBareinboim2014.Transport
