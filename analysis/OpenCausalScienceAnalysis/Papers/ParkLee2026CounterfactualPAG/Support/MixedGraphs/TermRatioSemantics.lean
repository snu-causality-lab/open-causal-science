import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteEventSums

/-! The two degenerate conditional branches and the response-table semantics
of a joint query on its original evidence domain. -/

namespace CtfLean.TermRatioSemantics

open WorldTerms FiniteExogenous KernelFactorization FiniteEventSums EvidenceCumulants

variable {V : Type} {Value : V → Type} {graph : WorldTerms.Graph V}
variable {bidirected : V → V → Prop} {Experiment : Type}

noncomputable def termProbability
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
    (atoms : List (TermAtom Value graph)) : ℝ :=
  mass m.law (fun state => termEventHolds m.mechanism.toModel state atoms)

def tableEvent (atoms : List (TermAtom Value graph)) (tables : ResponseState Value graph) : Prop :=
  termEventHolds (tableModel Value graph) tables atoms

theorem tableEvent_append (atoms evidence : List (TermAtom Value graph))
    (tables : ResponseState Value graph) :
    tableEvent (atoms ++ evidence) tables ↔ tableEvent atoms tables ∧ tableEvent evidence tables := by
  unfold tableEvent termEventHolds
  constructor
  · intro holds
    exact ⟨fun atom present => holds atom (List.mem_append.mpr (Or.inl present)),
      fun atom present => holds atom (List.mem_append.mpr (Or.inr present))⟩
  · rintro ⟨left, right⟩ atom present
    exact (List.mem_append.mp present).elim (left atom) (right atom)

theorem termProbability_eq_table_event_mass
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
    (atoms : List (TermAtom Value graph)) :
    termProbability m atoms = mass m.law (fun state => tableEvent atoms (responseState m.mechanism.toModel state)) :=
  (term_event_mass_compression m.mechanism.toModel (mass m.law) atoms).symm

theorem termProbability_zero_of_impossible
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
    (atoms : List (TermAtom Value graph)) (impossible : ¬ ∃ tables, tableEvent atoms tables) :
    termProbability m atoms = 0 := by
  rw [termProbability_eq_table_event_mass]
  have empty : (fun state => tableEvent atoms (responseState m.mechanism.toModel state)) =
      (fun _ => False) :=
    funext fun state => propext ⟨fun holds => impossible ⟨_, holds⟩, False.elim⟩
  rw [empty, mass_false]

theorem evidence_undefined_of_empty_table_event (evidence : List (TermAtom Value graph))
    (impossible : ¬ ∃ tables, tableEvent evidence tables)
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) :
    ¬ 0 < termProbability m evidence := by
  rw [termProbability_zero_of_impossible m evidence impossible]
  exact lt_irrefl 0

theorem conditional_identifiable_of_impossible_joint
    (experimentNodes : Experiment → List V) (outcome evidence : List (TermAtom Value graph))
    (impossible : ¬ ∃ tables, tableEvent (outcome ++ evidence) tables) :
    CtfLean.Identifiable (RealWeights.supplied experimentNodes)
      (fun (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) => 0 < termProbability m evidence)
      (fun m => termProbability m (outcome ++ evidence) / termProbability m evidence) := by
  intro first second _ _ _
  change termProbability first (outcome ++ evidence) / termProbability first evidence =
    termProbability second (outcome ++ evidence) / termProbability second evidence
  rw [termProbability_zero_of_impossible first _ impossible,
    termProbability_zero_of_impossible second _ impossible]
  simp only [zero_div]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, Nonempty (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)] [∀ v, DecidableEq (ResponseTable Value graph v)]

theorem table_event_possible_iff_positive_model
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (base : (v : V) → ResponseTable Value graph v) (atoms : List (TermAtom Value graph)) :
    (∃ tables, tableEvent atoms tables) ↔
      ∃ m : RealWeights.PositiveModel.{0, 0} Value graph bidirected, 0 < termProbability m atoms := by
  constructor
  · intro possible
    obtain ⟨region, _, zeroRegion, realizes⟩ :=
      open_uniform_cumulants bidirected symmetric at_least_two base
    obtain ⟨m, _, fullSupport, _⟩ := realizes 0 zeroRegion
    refine ⟨m, ?_⟩
    rw [termProbability_eq_table_event_mass]
    exact positive_of_full_response_support bidirected m fullSupport (tableEvent atoms) possible
  · rintro ⟨m, positive⟩
    by_contra impossible
    exact (evidence_undefined_of_empty_table_event atoms impossible m) positive

#print axioms termProbability_eq_table_event_mass
#print axioms evidence_undefined_of_empty_table_event
#print axioms conditional_identifiable_of_impossible_joint
#print axioms table_event_possible_iff_positive_model

end CtfLean.TermRatioSemantics
