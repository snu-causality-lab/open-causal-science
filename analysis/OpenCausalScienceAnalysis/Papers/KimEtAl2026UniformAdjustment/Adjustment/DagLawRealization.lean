import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagNoiseProduct
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagProjectionRoutes

/-!
Combine the construction from ordinary projection witnesses with the product
weights and event semantics of the routed model. Every observed event has
the same exact finite mass for every observed hard intervention.
-/

namespace NPAdjustment.FullDagRouting

open CtfLean.WorldTerms
open scoped Classical BigOperators

variable {Full Root : Type} {vis : Full → Prop} {g : Graph Full}
variable {Value Noise : Full → Type} {RootValue : Root → Type}
variable {Weight : Type} [CommMonoid Weight] [AddCommMonoid Weight]
variable [Fintype Full] [DecidableEq Full] [Fintype Root] [Fintype (Obs vis)]

theorem projection_realization_mass (w : BidirectedWitnesses g vis Root)
    (m : Canonical (projectionRoutes w) Value Noise RootValue)
    (hard : HardIntervention (fun x : Obs vis => Value x.val))
    (weight : (q : Token vis Root) → Message vis Noise RootValue q → Weight)
    (event : ((x : Obs vis) → Value x.val) → Prop)
    [Fintype (CanonicalState vis Noise RootValue)]
    [Fintype ((x : Full) → FullNoise (projectionRoutes w) Noise RootValue x)] :
    (∑ noise : (x : Full) → FullNoise (projectionRoutes w) Noise RootValue x,
      if event (observedOutput m noise hard) then
        ∏ x, fullNoiseWeight (projectionRoutes w) weight x (noise x)
      else 0) =
    (∑ state : CanonicalState vis Noise RootValue,
      if event (runHard m.toModel state hard) then ∏ q, weight q (sourceNoise state q)
      else 0) := by
  symm
  apply Fintype.sum_equiv (noiseGrouping (projectionRoutes w))
  intro state
  change (if event (runHard m.toModel state hard) then ∏ q, weight q (sourceNoise state q)
          else 0) =
    (if event (observedOutput m (groupNoise (projectionRoutes w) state) hard) then
       ∏ x, fullNoiseWeight (projectionRoutes w) weight x
         (groupNoise (projectionRoutes w) state x)
     else 0)
  simp only [projection_realization_hard, productWeights_group]

#print axioms projection_realization_mass

end NPAdjustment.FullDagRouting
