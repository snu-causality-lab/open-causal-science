import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ConditionalOracleComposition

/-! Finite-state counterpairs and their checked embedding into the native
measurable oracle interface. -/

namespace CtfLean.FiniteFactorCounterpairs

open WorldTerms ComparisonCongruence NamedDomainEnlargement
open KernelFactorization TermRatioSemantics MeasurableSCMCompression
open UniformEvidenceReduction UniformConditionalTheorem

variable {V : Type} {Name : V → Type} {graph : Graph V} {Experiment : Type}

structure FiniteCounterpair (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : List (TermAtom Name graph)) where
  alphabet : NamedAlphabet Name
  distinct : FactorNamesAreDistinct atoms alphabet.interpret
  first : RealWeights.PositiveModel.{0, 0} alphabet.carrier graph bidirected
  second : RealWeights.PositiveModel.{0, 0} alphabet.carrier graph bidirected
  firstFinite : Nonempty (Fintype first.State)
  secondFinite : Nonempty (Fintype second.State)
  agreement : RealWeights.supplied experiments first = RealWeights.supplied experiments second
  contrast : termProbability first (atoms.map (renameAtom alphabet.interpret)) ≠
    termProbability second (atoms.map (renameAtom alphabet.interpret))

private theorem ofFinite_query {Value : V → Type} {bidirected : V → V → Prop}
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) (atoms : List (TermAtom Value graph)) :
    (ofFinite m).val.termMass atoms = termProbability m atoms := by
  unfold SCM.termMass termProbability
  rw [show (ofFinite m).val.eventMass = mass m.law from ofFiniteSCM_eventMass m]
  rfl

noncomputable def FiniteCounterpair.toMeasurable {experiments : Experiment → List V}
    {bidirected : V → V → Prop} {atoms : List (TermAtom Name graph)}
    (pair : FiniteCounterpair experiments bidirected atoms) :
    FactorCounterpair experiments bidirected atoms where
  alphabet := pair.alphabet
  preserved := pair.distinct
  first := ofFinite pair.first
  second := ofFinite pair.second
  agreement := (ofFinite_supplied pair.first experiments).trans
    (pair.agreement.trans (ofFinite_supplied pair.second experiments).symm)
  contrast := by
    rw [ofFinite_query, ofFinite_query]
    exact pair.contrast

#print axioms FiniteCounterpair.toMeasurable

end CtfLean.FiniteFactorCounterpairs
