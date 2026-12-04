module
public import OpenCausalScience.Probability.FiniteSummation

/-! Shpitser and Pearl, UAI 2009, Figure 1(a). The independent mediator
noise is represented by a kernel depending only on the assigned treatment. -/

namespace OpenCausalScience.Papers.ShpitserPearl2009.FrontDoorETT

open Probability.FiniteSummation

@[expose] public section

variable {U X Z Y : Type}

structure Model (U X Z Y : Type) where
  latent : U → Rat
  treatment : U → X → Rat
  mediator : X → Z → Rat
  outcome : U → Z → Y → Rat

variable (m : Model U X Z Y) (latentStates : List U)

def treatmentMass (x : X) : Rat :=
  sumOver latentStates (fun u => m.latent u * m.treatment u x)

def outcomeTreatmentMass (x : X) (z : Z) (y : Y) : Rat :=
  sumOver latentStates (fun u => m.latent u * m.treatment u x * m.outcome u z y)

/-- The observed joint cell of treatment, mediator and outcome. -/
def observed (x : X) (z : Z) (y : Y) : Rat :=
  m.mediator x z * outcomeTreatmentMass m latentStates x z y

def mediatorTreatmentMass (x : X) (z : Z) : Rat :=
  m.mediator x z * treatmentMass m latentStates x

/-- Keeps the factual treatment mechanism and uses the assigned treatment at the mediator. -/
def conditionalResponse (mediatorStates : List Z) (assigned factual : X) (y : Y) : Rat :=
  sumOver mediatorStates (fun z => m.mediator assigned z *
    outcomeTreatmentMass m latentStates factual z y) / treatmentMass m latentStates factual

/-- Figure 1(a)'s ETT formula, with every conditional denominator explicit. -/
theorem frontdoor_ett (mediatorStates : List Z) (assigned factual : X) (y : Y)
    (assignedSupport : treatmentMass m latentStates assigned ≠ 0)
    (_factualSupport : treatmentMass m latentStates factual ≠ 0)
    (mediatorSupport : ∀ z ∈ mediatorStates, m.mediator factual z ≠ 0) :
    conditionalResponse m latentStates mediatorStates assigned factual y =
      sumOver mediatorStates (fun z =>
        (mediatorTreatmentMass m latentStates assigned z / treatmentMass m latentStates assigned) *
          (observed m latentStates factual z y / mediatorTreatmentMass m latentStates factual z)) := by
  unfold conditionalResponse
  rw [Rat.div_def, ← sum_mul_right]
  apply sum_congr
  intro z hz
  have unconditional :
      mediatorTreatmentMass m latentStates assigned z / treatmentMass m latentStates assigned =
        m.mediator assigned z :=
    Rat.mul_div_cancel assignedSupport
  have conditional :
      observed m latentStates factual z y / mediatorTreatmentMass m latentStates factual z =
        outcomeTreatmentMass m latentStates factual z y / treatmentMass m latentStates factual := by
    unfold observed mediatorTreatmentMass
    exact scaled_ratio _ _ _ (mediatorSupport z hz)
  rw [unconditional, conditional, Rat.div_def, Rat.mul_assoc]

/-- If treatment is binary, consistency determines the one off-diagonal
counterfactual cell from the intervention marginal and the observational cell. -/
theorem binary_ett_from_intervention (factualMass observedJoint intervened otherJoint : Rat)
    (partition : intervened = observedJoint + otherJoint) :
    otherJoint / factualMass = (intervened - observedJoint) / factualMass := by
  rw [partition]
  congr 1
  grind

end
end OpenCausalScience.Papers.ShpitserPearl2009.FrontDoorETT
