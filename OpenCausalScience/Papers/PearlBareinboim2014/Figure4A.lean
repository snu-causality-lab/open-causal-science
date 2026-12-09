module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MixedSeparation
public import OpenCausalScience.Papers.BoekenEtAl2024.DomainPivot
public import OpenCausalScience.Papers.SaadatiTian2019.Criterion

/-! # S-admissibility and source support in Figure 4(a)

Pearl and Bareinboim, Statistical Science 29(4), 2014, pp. 579–595,
Equation (3.1), Figure 4(a), Theorem 2 and Corollary 1.
https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf

The graph check retains both confounding arcs before intervention. The
probability result is for the finite Figure 4(a) factorization. Separate
latent roots affect `(X,Y)` and `(X,Z)`, only the mechanism for `Z` varies
by domain, and the `X` mechanism drops out in a source or target trial.
The unsupported witness concerns inputs with X-only source experiments.
-/

namespace OpenCausalScience.Papers.PearlBareinboim2014.Figure4A

open BoekenEtAl2024.DomainPivot
open Probability.FiniteSummation
open SaadatiTian2019.Criterion (cutIncoming)

@[expose] public section

/-- Vertex order is S, Z, X, Y. Both bows are part of the published panel. -/
def figure4a : MixedGraph 4 :=
  MixedGraph.ofArcs [(0, 1), (1, 2), (1, 3), (2, 3)] [(1, 2), (2, 3)]

def interventionGraph : MixedGraph 4 := cutIncoming figure4a (· == 2)

def sAdmissible (adjustForZ : Bool) : Bool :=
  interventionGraph.mSeparated (· == 0) (· == 3) fun v =>
    v == 2 || (adjustForZ && v == 1)

theorem graph_checks : sAdmissible true = true ∧ sAdmissible false = false := by
  apply of_decide_eq_true
  cbv

theorem no_active_path_with_z :
    ¬ interventionGraph.PathConnected (· == 0) (· == 3) (fun v => v == 2 || v == 1) := by
  apply (MixedGraph.m_separated_iff_no_path interventionGraph (· == 0) (· == 3)
    (fun v => v == 2 || v == 1) (by decide) (by decide)).mp
  exact graph_checks.1

theorem active_path_without_z :
    interventionGraph.PathConnected (· == 0) (· == 3) (· == 2) := by
  apply Classical.byContradiction
  intro disconnected
  have separated := (MixedGraph.m_separated_iff_no_path interventionGraph (· == 0) (· == 3)
    (· == 2) (by decide) (by decide)).mpr disconnected
  have notSeparated : interventionGraph.mSeparated (· == 0) (· == 3) (· == 2) = false := by
    simpa only [sAdmissible, Bool.false_and, Bool.or_false] using graph_checks.2
  rw [notSeparated] at separated
  contradiction

section FiniteFactors

variable {U W Y : Type}

/-- The roots U and W pertain to the bows X–Y and X–Z respectively. -/
structure LatentFactors (U W Y : Type) where
  us : List U
  ws : List W
  outcomes : List Y
  uMass : U → Rat
  wMass : W → Rat
  response : Bool → Bool → U → Y → Rat

variable (factors : LatentFactors U W Y)

def covariateMass (covariate : W → Bool → Rat) (z : Bool) : Rat :=
  sumOver factors.ws fun w => factors.wMass w * covariate w z

def responseMass (x z : Bool) (y : Y) : Rat :=
  sumOver factors.us fun u => factors.uMass u * factors.response x z u y

/-- Joint `(Z,Y)` mass after setting the trial arm `x`, before marginalizing
either variable. The product uses independence of the latent roots. -/
def armJoint (covariate : W → Bool → Rat) (x z : Bool) (y : Y) : Rat :=
  sumOver factors.ws fun w =>
    sumOver factors.us fun u =>
      (factors.wMass w * covariate w z) * (factors.uMass u * factors.response x z u y)

theorem arm_joint_factor (covariate : W → Bool → Rat) (x z : Bool) (y : Y) :
    armJoint factors covariate x z y =
      covariateMass factors covariate z * responseMass factors x z y :=
  sum_product factors.ws factors.us _ _

variable (rootNorm : sumOver factors.us factors.uMass = 1)
variable (rowNorm : ∀ x z u, sumOver factors.outcomes (factors.response x z u) = 1)
include rootNorm rowNorm

theorem arm_covariate_mass (covariate : W → Bool → Rat) (x z : Bool) :
    pivotMass factors.outcomes (armJoint factors covariate) x z =
      covariateMass factors covariate z := by
  have responseNorm : sumOver factors.outcomes (responseMass factors x z) = 1 := by
    unfold responseMass
    rw [sum_swap, ← rootNorm]
    apply sum_congr
    intro u _
    rw [sum_mul_left, rowNorm, Rat.mul_one]
  unfold pivotMass
  calc
    _ = sumOver factors.outcomes (fun y =>
        covariateMass factors covariate z * responseMass factors x z y) :=
      sum_congr _ _ _ (fun y _ => arm_joint_factor factors covariate x z y)
    _ = covariateMass factors covariate z := by rw [sum_mul_left, responseNorm, Rat.mul_one]

/-- The stratum-specific interventional mean is a common response of U and
the outcome mechanism. Its domain-specific covariate mass cancels. -/
theorem arm_stratum_mean (covariate : W → Bool → Rat) (payoff : Y → Rat)
    (x z : Bool) (supported : covariateMass factors covariate z ≠ 0) :
    pivotMean factors.outcomes payoff (armJoint factors covariate) x z =
      sumOver factors.outcomes (fun y => responseMass factors x z y * payoff y) := by
  unfold pivotMean pivotMoment
  rw [arm_covariate_mass factors rootNorm rowNorm]
  simp only [arm_joint_factor, Rat.mul_assoc, sum_mul_left]
  rw [Rat.mul_comm (covariateMass factors covariate z), Rat.mul_div_cancel supported]

theorem arm_stratum_invariance (source target : W → Bool → Rat) (payoff : Y → Rat)
    (x z : Bool)
    (sourceSupport : covariateMass factors source z ≠ 0)
    (targetSupport : covariateMass factors target z ≠ 0) :
    pivotMean factors.outcomes payoff (armJoint factors source) x z =
      pivotMean factors.outcomes payoff (armJoint factors target) x z := by
  rw [arm_stratum_mean factors rootNorm rowNorm source payoff x z sourceSupport,
    arm_stratum_mean factors rootNorm rowNorm target payoff x z targetSupport]

/-- Finite specialization of the Corollary 1 weighting step. In the
factorization, the covariate mass is unaffected by the assignment of X. -/
theorem arm_transport (source target : W → Bool → Rat) (payoff : Y → Rat)
    (x : Bool)
    (nonnegative : ∀ z y, 0 ≤ armJoint factors target x z y)
    (targetNorm : sumOver [false, true] (covariateMass factors target) = 1)
    (coverage : ∀ z, covariateMass factors target z ≠ 0 → covariateMass factors source z ≠ 0) :
    (sumOver [false, true] fun z =>
      pivotMean factors.outcomes payoff (armJoint factors source) x z *
        covariateMass factors target z) =
      targetMean [false, true] factors.outcomes payoff (armJoint factors target) x := by
  have targetMass (arm z : Bool) :
      pivotMass factors.outcomes (armJoint factors target) arm z =
        covariateMass factors target z := arm_covariate_mass factors rootNorm rowNorm target arm z
  have sourceMass (arm z : Bool) :
      pivotMass factors.outcomes (armJoint factors source) arm z =
        covariateMass factors source z := arm_covariate_mass factors rootNorm rowNorm source arm z
  have targetMassFn :
      pivotMass factors.outcomes (armJoint factors target) = fun _ => covariateMass factors target :=
    funext fun arm => funext (targetMass arm)
  have weighted := transported_mean_eq [false, true] factors.outcomes payoff
    (armJoint factors source) (armJoint factors target) x (fun z _ y _ => nonnegative z y)
    (by rw [targetMassFn]; intro zero; rw [targetNorm] at zero; contradiction)
    (by
      intro z _ present
      rw [sourceMass]
      rw [targetMass] at present
      exact coverage z present)
    (by
      intro z _ presentSource presentTarget
      rw [sourceMass] at presentSource
      rw [targetMass] at presentTarget
      exact arm_stratum_invariance factors rootNorm rowNorm source target payoff x z
        presentSource presentTarget)
  have invOne : (1 : Rat)⁻¹ = 1 := by decide +kernel
  simpa only [targetMassFn, transportedMean, targetNorm, Rat.div_def, invOne, Rat.mul_one] using weighted

end FiniteFactors

def bits : List Bool := [false, true]

def bitMass (probability : Rat) (value : Bool) : Rat :=
  if value then probability else 1 - probability

def bitValue (value : Bool) : Rat := if value then 1 else 0

def sourceCovariate (supported w z : Bool) : Rat :=
  bitMass (if supported then (if w then 3/8 else 1/8) else 0) z

def targetCovariate (w z : Bool) : Rat :=
  bitMass (if w then 7/8 else 5/8) z

def outcome (second x z u y : Bool) : Rat :=
  bitMass
    (if second && x && z && u then 1/6 else (1 + bitValue x + 2 * bitValue z + bitValue u)/6) y

def binaryFactors (second : Bool) : LatentFactors Bool Bool Bool where
  us := bits
  ws := bits
  outcomes := bits
  uMass := fun _ => 1/2
  wMass := fun _ => 1/2
  response := outcome second

def targetWeight (z : Bool) : Rat := covariateMass (binaryFactors false) targetCovariate z

def sourceArmCell (supported : Bool) (x z y : Bool) : Rat :=
  armJoint (binaryFactors false) (sourceCovariate supported) x z y

def transportedRisk (supported : Bool) (x : Bool) : Option Rat :=
  let source := sourceArmCell supported
  if bits.any fun z => targetWeight z != 0 && pivotMass bits source x z == 0 then none
  else some (sumOver bits fun z =>
    if targetWeight z == 0 then 0 else
      targetWeight z * pivotMean bits bitValue source x z)

def targetRisk (second x : Bool) : Rat :=
  sumOver bits fun z => armJoint (binaryFactors second) targetCovariate x z true

def naturalJoint (second : Bool) (covariate : Bool → Bool → Rat) (x z y : Bool) : Rat :=
  let factors := binaryFactors second
  sumOver factors.ws fun w =>
    sumOver factors.us fun u =>
      if x == (u ^^ (z || w)) then
        (factors.wMass w * covariate w z) * (factors.uMass u * factors.response x z u y)
      else 0

theorem positive_weights : (targetWeight false, targetWeight true) = (1/4, 3/4) := by
  decide +kernel

theorem observed_target_weight (second z : Bool) :
    (sumOver bits fun x => sumOver bits (naturalJoint second targetCovariate x z)) =
      targetWeight z := by
  cases second <;> cases z <;> decide +kernel

theorem positive_arm :
    (sourceArmCell true true false false, sourceArmCell true true false true,
      sourceArmCell true true true false, sourceArmCell true true true true) =
      (7/16, 5/16, 1/16, 3/16) := by
  decide +kernel

theorem positive_transport_eq_target (x : Bool) :
    transportedRisk true x = some (targetRisk false x) := by
  have weighting := arm_transport (binaryFactors false)
    (by decide +kernel)
    (by intro x z u; cases x <;> cases z <;> cases u <;> decide +kernel)
    (sourceCovariate true) targetCovariate bitValue x
    (by intro z y; cases x <;> cases z <;> cases y <;> decide +kernel)
    (by decide +kernel)
    (by intro z _; cases z <;> decide +kernel)
  calc
    _ = some (sumOver bits fun z =>
        pivotMean bits bitValue (sourceArmCell true) x z * targetWeight z) := by
      cases x <;> decide +kernel
    _ = some (targetMean bits bits bitValue (armJoint (binaryFactors false) targetCovariate) x) :=
      congrArg some weighting
    _ = _ := by cases x <;> decide +kernel

theorem positive_transport :
    transportedRisk true true = some (2/3) ∧ targetRisk false true = 2/3 := by
  decide +kernel

theorem missing_source_support :
    targetWeight true = 3/4 ∧ pivotMass bits (sourceArmCell false) true true = 0 ∧
      transportedRisk false true = none := by
  decide +kernel

theorem witness_observed_eq (x z y : Bool) :
    naturalJoint false (sourceCovariate false) x z y =
      naturalJoint true (sourceCovariate false) x z y ∧
    naturalJoint false targetCovariate x z y = naturalJoint true targetCovariate x z y := by
  cases x <;> cases z <;> cases y <;> decide +kernel

theorem witness_source_arms_eq (x z y : Bool) :
    armJoint (binaryFactors false) (sourceCovariate false) x z y =
      armJoint (binaryFactors true) (sourceCovariate false) x z y := by
  cases x <;> cases z <;> cases y <;> decide +kernel

theorem witness_target_differs :
    targetRisk false true = 2/3 ∧ targetRisk true true = 5/12 := by
  decide +kernel

end

end OpenCausalScience.Papers.PearlBareinboim2014.Figure4A
