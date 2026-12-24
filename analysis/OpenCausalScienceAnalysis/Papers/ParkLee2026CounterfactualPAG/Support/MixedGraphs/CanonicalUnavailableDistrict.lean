import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UnavailableAssignmentContrast
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalRecordingWitness

/-! The unavailable consistent district of the canonical normalized DAG
yields a positive finite counterpair for the original term conjunction. -/

namespace CtfLean.CanonicalUnavailableDistrict

open WorldTerms Congruence FiniteExogenous TermDAGEvaluation DomainExtension
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open CanonicalTermDAG NormalizedComponentAtoms CanonicalRecordingWitness
open UnavailableAssignmentContrast TermRatioSemantics

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} [∀ x, Fintype (Value x)]
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

private theorem finite_enumerated (A : Type) [Fintype A] : Enumerated A :=
  ⟨Finset.univ.toList, fun v => Finset.mem_toList.mpr (Finset.mem_univ v)⟩

@[instance_reducible]
private noncomputable def tableFintype (fallback : Valuation Value) (v : V) :
    Fintype (ResponseTable Value graph v) := by
  classical
  let rows := response_table_finite (graph := graph) (finite_enumerated V)
    (fun x => finite_enumerated (Value x)) fallback v
  exact Fintype.ofList (Classical.choose rows) (Classical.choose_spec rows)

omit [Fintype V] [DecidableEq V] in
private theorem another_value (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (v : V) (a : Value v) : ∃ b, b ≠ a := by
  classical
  by_contra no
  have same (b : Value v) : b = a := Classical.byContradiction fun different => no ⟨b, different⟩
  let _ : Subsingleton (Value v) := ⟨fun b c => (same b).trans (same c).symm⟩
  exact (not_lt_of_ge (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)) (atLeastTwo v)

private noncomputable def referenceFrom (value : Valuation Value) : ReferenceValues Value := by
  classical
  refine ⟨value, fun v => (Finset.univ.erase (value v)).toList, ?_, ?_, ?_⟩
  · intro v
    exact Finset.nodup_toList _
  · intro v
    simp
  · intro v a different
    simp [different]

variable (atoms : List (TermAtom Value graph))

local notation "Normal" => blockAtoms atoms (fun _ => True)
local notation "Nodes" => HasNode Normal
local notation "DAG" => canonical Normal

/-- The consistent unavailable branch, stated using the original query
atoms and the canonical DAG derived from their normalization. -/
theorem canonical_unavailable_district_counterpair {Experiment : Type}
    (experimentNodes : Experiment → List V)
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable Normal)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (symbolicConsistency : ∀ block, District (ambient graph bidirected) Nodes block →
      SymbolicallyConsistent DAG block)
    {target : V → Prop} (district : District (ambient graph bidirected) Nodes target)
    (unavailable : ¬ IsSuppliedIntrinsic graph bidirected experimentNodes target) :
    ∃ enlarge : Extension Value (RecordDomains.Recorded graph Value),
      ∃ first second : RealWeights.PositiveModel.{0,0} (RecordDomains.Recorded graph Value) graph bidirected,
        Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
        RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
        termProbability first (atoms.map (includeAtom enlarge)) ≠
          termProbability second (atoms.map (includeAtom enlarge)) := by
  classical
  let fallback (v : V) : Value v :=
    Classical.choice (Fintype.card_pos_iff.mp ((Nat.zero_lt_one).trans (atLeastTwo v)))
  let _ := tableFintype (graph := graph) fallback
  let assignment := queryAssignment DAG fallback
  have agrees : AgreesWithQuery DAG assignment := queryAssignment_agrees DAG fallback
  let value (v : V) : Value v :=
    if present : Nodes v then Classical.choose (another_value atLeastTwo v (assignment v present)) else fallback v
  let reference := referenceFrom value
  have offReference (v : V) (present : Nodes v) : assignment v present ≠ reference.reference v := by
    change assignment v present ≠ value v
    rw [show value v = Classical.choose (another_value atLeastTwo v (assignment v present)) from dite_eq_left present]
    exact (Classical.choose_spec (another_value atLeastTwo v (assignment v present))).symm
  obtain ⟨left, right, supplied, contrast⟩ :=
    unavailable_consistent_district_assignment_counterpair experimentNodes (finite_enumerated V)
      reference (another_value atLeastTwo) symmetric atLeastTwo DAG assignment agrees offReference
      fallback symbolicConsistency district unavailable
  exact ⟨RecordTermEmbedding.extension (RecordDomains.shape graph Value) DAG assignment fallback,
    canonical_recorded_counterpair experimentNodes atoms consistent unique fallback assignment agrees
      left right supplied contrast⟩

#print axioms canonical_unavailable_district_counterpair

end CtfLean.CanonicalUnavailableDistrict
