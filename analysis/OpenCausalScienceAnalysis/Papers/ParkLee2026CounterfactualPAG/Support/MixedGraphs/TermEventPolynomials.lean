import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ResponseEventPolynomials

/-! Structural-term query and evidence probabilities are evaluations of
polynomials on the connected response-cumulant coordinates. -/

namespace CtfLean.TermEventPolynomials

open WorldTerms FiniteExogenous KernelFactorization
open CompleteMomentLabels CombinatorialCumulants EvidenceMixedMoments OpenControlledSCMs
open ResponseEventPolynomials

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (bidirected : V → V → Prop) (reference : Valuation Value)

local notation "Coordinate" => Label (Connected bidirected) (ControlledCumulantMap.Basis (graph := graph) reference)

noncomputable def termEventPolynomial (atoms : List (TermAtom Value graph)) :
    MvPolynomial Coordinate ℝ :=
  eventPolynomial reference bidirected (fun tables => termEventHolds (tableModel Value graph) tables atoms)

theorem term_event_mass_eq_eval
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : Coordinate → ℝ)
    (has : HasCumulants
      (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      (zeroExtend theta))
    (atoms : List (TermAtom Value graph)) :
    mass m.law (fun state => termEventHolds m.mechanism.toModel state atoms) =
      MvPolynomial.eval (connectedCumulants bidirected reference m)
        (termEventPolynomial bidirected reference atoms) := by
  rw [← term_event_mass_compression m.mechanism.toModel (mass m.law) atoms]
  simpa only [pushforward, termEventPolynomial] using
    event_mass_eq_eval_connected_cumulants reference m theta has
      (fun tables => termEventHolds (tableModel Value graph) tables atoms)

/-- Use the two polynomials for the actual numerator and evidence events.
The statement also gives the equality at zero under Lean's total division;
conditional probability uses its restriction to positive evidence. -/
theorem term_event_ratio_eq_eval
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : Coordinate → ℝ)
    (has : HasCumulants
      (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      (zeroExtend theta))
    (query evidence : List (TermAtom Value graph)) :
    mass m.law (fun state => termEventHolds m.mechanism.toModel state (query ++ evidence)) /
        mass m.law (fun state => termEventHolds m.mechanism.toModel state evidence) =
      MvPolynomial.eval (connectedCumulants bidirected reference m)
          (termEventPolynomial bidirected reference (query ++ evidence)) /
        MvPolynomial.eval (connectedCumulants bidirected reference m)
          (termEventPolynomial bidirected reference evidence) := by
  rw [term_event_mass_eq_eval bidirected reference m theta has (query ++ evidence),
    term_event_mass_eq_eval bidirected reference m theta has evidence]

#print axioms term_event_mass_eq_eval
#print axioms term_event_ratio_eq_eval

end CtfLean.TermEventPolynomials
