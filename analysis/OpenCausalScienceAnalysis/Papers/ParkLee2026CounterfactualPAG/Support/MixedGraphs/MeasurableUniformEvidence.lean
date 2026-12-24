import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformEvidenceReduction
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableIdentification

/-! The named-alphabet graph-uniform model-pair definitions can use native
measurable models or finite real-weight models on each alphabet. -/

namespace CtfLean.UniformEvidenceReduction

open WorldTerms FiniteExogenous ComparisonCongruence NamedDomainEnlargement
open MeasurableSCMCompression TermRatioSemantics

variable {V : Type} {Name : V → Type} {graph : Graph V} {Experiment : Type}

private abbrev ModelMeasureOn (alphabet : NamedAlphabet Name) (graph : Graph V)
    (bidirected : V → V → Prop) :=
  PositiveSCM.{0, 0} alphabet.carrier graph bidirected

def MeasurableFactorIdentifiable (alphabet : NamedAlphabet Name)
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : List (TermAtom Name graph)) : Prop :=
  CtfLean.Identifiable
    (fun m : ModelMeasureOn alphabet graph bidirected => m.val.supplied experiments)
    (fun _ => True)
    (fun m => m.val.termMass (atoms.map (renameAtom alphabet.interpret)))

def MeasurableConditionalIdentifiable (alphabet : NamedAlphabet Name)
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (outcome evidence : List (TermAtom Name graph)) : Prop :=
  CtfLean.Identifiable
    (fun m : ModelMeasureOn alphabet graph bidirected => m.val.supplied experiments)
    (fun m => 0 < m.val.termMass (evidence.map (renameAtom alphabet.interpret)))
    (fun m => m.val.conditional (outcome.map (renameAtom alphabet.interpret))
      (evidence.map (renameAtom alphabet.interpret)))

/-- An alphabet for a factor only has to distinguish the names that
actually occur in that factor. -/
def UniformMeasurableFactorIdentifiable (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : List (TermAtom Name graph)) : Prop :=
  ∀ alphabet : NamedAlphabet Name,
    FactorNamesAreDistinct atoms alphabet.interpret →
      MeasurableFactorIdentifiable alphabet experiments bidirected atoms

/-- For the original query all its names are kept distinct, and the
two models are compared only where the original evidence is positive. -/
def UniformMeasurableConditionalIdentifiable (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (outcome evidence : List (TermAtom Name graph)) : Prop :=
  ∀ alphabet : NamedAlphabet Name,
    NamesPreserved alphabet → MeasurableConditionalIdentifiable alphabet experiments bidirected outcome evidence

private theorem domains_enumerated (alphabet : NamedAlphabet Name) (x : V) :
    Enumerated (alphabet.carrier x) :=
  ⟨Finset.univ.toList, fun value => Finset.mem_toList.mpr (Finset.mem_univ value)⟩

theorem factor_identifiable_iff_measurable (vertices : Enumerated V)
    (alphabet : NamedAlphabet Name) (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : List (TermAtom Name graph)) :
    FactorIdentifiable alphabet experiments bidirected atoms ↔
      MeasurableFactorIdentifiable alphabet experiments bidirected atoms := by
  simpa only [FactorIdentifiable, MeasurableFactorIdentifiable,
    SCM.responseLaw_tableEvent, finiteResponseLaw_tableEvent] using
    (response_identifiable_iff_finite (bidirected := bidirected) vertices
      (domains_enumerated alphabet) alphabet.reference experiments (fun _ => True)
      (fun law => law (tableEvent (atoms.map (renameAtom alphabet.interpret))))).symm

theorem named_conditional_identifiable_iff_measurable (vertices : Enumerated V)
    (alphabet : NamedAlphabet Name) (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (outcome evidence : List (TermAtom Name graph)) :
    ConditionalIdentifiable alphabet experiments bidirected outcome evidence ↔
      MeasurableConditionalIdentifiable alphabet experiments bidirected outcome evidence := by
  simpa only [ConditionalIdentifiable, MeasurableConditionalIdentifiable, List.map_append] using
    (MeasurableSCMCompression.conditional_identifiable_iff_finite (bidirected := bidirected)
      vertices (domains_enumerated alphabet) alphabet.reference experiments
        (outcome.map (renameAtom alphabet.interpret)) (evidence.map (renameAtom alphabet.interpret))).symm

theorem uniform_factor_identifiable_iff_measurable (vertices : Enumerated V)
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : List (TermAtom Name graph)) :
    UniformFactorIdentifiable experiments bidirected atoms ↔
      UniformMeasurableFactorIdentifiable experiments bidirected atoms := by
  constructor
  · intro identified alphabet preserves
    exact (factor_identifiable_iff_measurable vertices alphabet experiments bidirected atoms).mp
      (identified alphabet preserves)
  · intro identified alphabet preserves
    exact (factor_identifiable_iff_measurable vertices alphabet experiments bidirected atoms).mpr
      (identified alphabet preserves)

theorem uniform_conditional_identifiable_iff_measurable (vertices : Enumerated V)
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (outcome evidence : List (TermAtom Name graph)) :
    UniformConditionalIdentifiable experiments bidirected outcome evidence ↔
      UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence := by
  constructor
  · intro identified alphabet preserves
    exact (named_conditional_identifiable_iff_measurable vertices alphabet experiments bidirected outcome
      evidence).mp (identified alphabet preserves)
  · intro identified alphabet preserves
    exact (named_conditional_identifiable_iff_measurable vertices alphabet experiments bidirected outcome
      evidence).mpr (identified alphabet preserves)

/-- The adapter applies to a family of residual factors selected by any
symbolic criterion, such as membership in either multiset difference. -/
theorem uniform_factor_family_identifiable_iff_measurable {Index : Type*} (vertices : Enumerated V)
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : Index → List (TermAtom Name graph)) (survives : Index → Prop) :
    (∀ factor, survives factor → UniformFactorIdentifiable experiments bidirected (atoms factor)) ↔
      (∀ factor, survives factor → UniformMeasurableFactorIdentifiable experiments bidirected (atoms factor)) := by
  constructor
  · intro identified factor kept
    exact (uniform_factor_identifiable_iff_measurable vertices experiments bidirected (atoms factor)).mp
      (identified factor kept)
  · intro identified factor kept
    exact (uniform_factor_identifiable_iff_measurable vertices experiments bidirected (atoms factor)).mpr
      (identified factor kept)

#print axioms factor_identifiable_iff_measurable
#print axioms named_conditional_identifiable_iff_measurable
#print axioms uniform_factor_identifiable_iff_measurable
#print axioms uniform_conditional_identifiable_iff_measurable
#print axioms uniform_factor_family_identifiable_iff_measurable

end CtfLean.UniformEvidenceReduction
