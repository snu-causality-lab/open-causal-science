import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalUnavailableTauCell
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalRecordedTermWitness
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalUnavailableDistrict

/-! Keep the product roots in the unavailable-component witness for the
original canonical term event. -/

namespace CtfLean.UnavailableAssignmentContrast

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates UnavailableTauCellWitness
open RationalWitnessWeights CliqueRootRecording

variable {V : Type} {Value : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable {retained : V → Prop}

private abbrev SCM (Value : V → Type) (graph : WorldTerms.Graph V) (bidirected : V → V → Prop) :=
  RealWeights.PositiveModel.{0,0} Value graph bidirected

private theorem rooted_districts_share_eq {G : IntrinsicSinks.Graph V} {R C D : V → Prop}
    (first : District G R C) (second : District G R D) {x : V} (inC : C x) (inD : D x) :
    C = D := by
  obtain ⟨a, _, fromA⟩ := first
  obtain ⟨b, _, fromB⟩ := second
  have xB := ((fromB x).mp inD).2.reverse
    (by intro _ _ edge; exact ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
  have ab := ((fromA x).mp inC).2.trans xB
  have ba := ab.reverse (by intro _ _ edge; exact ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
  funext y
  apply propext
  constructor
  · intro member
    have linked := (fromA y).mp member
    exact (fromB y).mpr ⟨linked.1, ba.trans linked.2⟩
  · intro member
    have linked := (fromB y).mp member
    exact (fromA y).mpr ⟨linked.1, ab.trans linked.2⟩

private theorem rooted_district_in_list {G : IntrinsicSinks.Graph V} {R target : V → Prop}
    (blocks : List (V → Prop)) (actual : ∀ block ∈ blocks, District G R block)
    (cover : unionOf blocks = R) (district : District G R target) : target ∈ blocks := by
  obtain ⟨root, rootIn, fromRoot⟩ := district
  have inTarget := (fromRoot root).mpr ⟨rootIn, Walk.refl _⟩
  have inUnion : unionOf blocks root := cover.symm ▸ rootIn
  obtain ⟨found, listed, present⟩ := inUnion
  have same := rooted_districts_share_eq ⟨root, rootIn, fromRoot⟩ (actual found listed) inTarget present
  exact same.symm ▸ listed

variable [Fintype V] [DecidableEq V]
variable [∀ x, Fintype (Value x)] [∀ x, DecidableEq (Value x)]
variable [∀ x, Fintype (ResponseTable Value graph x)]
variable [∀ x, DecidableEq (ResponseTable Value graph x)]

/-- The selected complete assignment is a genuine counterexample on the
provided kernels when one of its consistent districts is unavailable. -/
theorem unavailable_consistent_district_assignment_counterpair_with_rational_weights {Experiment : Type}
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment)
    (offReference : ∀ v (present : retained v), assignment v present ≠ reference.reference v)
    (fallback : Valuation Value)
    (consistent : ∀ block, District (ambient graph bidirected) retained block →
      SymbolicallyConsistent dag block)
    {target : V → Prop} (district : District (ambient graph bidirected) retained target)
    (unavailable : ¬ IsSuppliedIntrinsic graph bidirected experimentNodes target) :
    ∃ first second : SCM Value graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      mass first.law (dag.assignmentHolds first.mechanism.toModel assignment) ≠
        mass second.law (dag.assignmentHolds second.mechanism.toModel assignment) := by
  obtain ⟨entries, complete⟩ := vertices
  obtain ⟨blocks, actual, cover, separated⟩ :=
    districts_exist entries complete (ambient graph bidirected) retained
  have listed := rooted_district_in_list blocks actual cover district
  let row := fullRow dag target assignment fallback
  have nonreference (v : V) (sink : SinkKernels.IsSink graph target v) :
      row v ≠ reference.reference v := by
    have retainedV : retained v := by
      obtain ⟨_, _, found⟩ := district
      exact ((found v).mp sink.contains).1
    have selected : row v = assignment v retainedV :=
      fullRow_output dag target (consistent target district) assignment agrees fallback v retainedV sink.contains
    rw [selected]
    exact offReference v retainedV
  obtain ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, supplied, contrast, sameOther⟩ :=
    unavailable_district_kernel_counterpair_with_rational_weights experimentNodes ⟨entries, complete⟩ reference different
      symmetric atLeastTwo district unavailable row nonreference
  refine ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, supplied, ?_⟩
  exact assignment_contrast_of_one_kernel_change dag assignment agrees fallback first second blocks
    separated (fun v => Iff.of_eq (congrFun cover.symm v))
    (fun block member => consistent block (actual block member)) listed contrast sameOther

end CtfLean.UnavailableAssignmentContrast

namespace CtfLean.CanonicalUnavailableDistrict

open WorldTerms Congruence FiniteExogenous TermDAGEvaluation DomainExtension
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open CanonicalTermDAG CanonicalNormalizedDAG NormalizedComponentAtoms CanonicalRecordingWitness
open UnavailableAssignmentContrast TermRatioSemantics PositiveRecordedCounterpair
open RationalWitnessWeights CliqueRootRecording

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} [∀ x, Fintype (Value x)]
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

private theorem rooted_finite_enumerated (A : Type) [Fintype A] : Enumerated A :=
  ⟨Finset.univ.toList, fun v => Finset.mem_toList.mpr (Finset.mem_univ v)⟩

@[instance_reducible]
private noncomputable def rooted_tableFintype (fallback : Valuation Value) (v : V) :
    Fintype (ResponseTable Value graph v) := by
  classical
  let rows := response_table_finite (graph := graph) (rooted_finite_enumerated V)
    (fun x => rooted_finite_enumerated (Value x)) fallback v
  exact Fintype.ofList (Classical.choose rows) (Classical.choose_spec rows)

omit [Fintype V] [DecidableEq V] in
private theorem rooted_another_value (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (v : V) (a : Value v) : ∃ b, b ≠ a := by
  classical
  by_contra no
  have same (b : Value v) : b = a := Classical.byContradiction fun different => no ⟨b, different⟩
  let _ : Subsingleton (Value v) := ⟨fun b c => (same b).trans (same c).symm⟩
  exact (not_lt_of_ge (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)) (atLeastTwo v)

private noncomputable def rooted_referenceFrom (value : Valuation Value) : ReferenceValues Value := by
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
theorem canonical_unavailable_district_counterpair_with_rational_weights {Experiment : Type}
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
        (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
        (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
        RationalRows first.law ∧ RationalRows second.law ∧
        RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
        termProbability first (atoms.map (includeAtom enlarge)) ≠
          termProbability second (atoms.map (includeAtom enlarge)) := by
  classical
  let fallback (v : V) : Value v :=
    Classical.choice (Fintype.card_pos_iff.mp ((Nat.zero_lt_one).trans (atLeastTwo v)))
  let _ := rooted_tableFintype (graph := graph) fallback
  let assignment := queryAssignment DAG fallback
  have agrees : AgreesWithQuery DAG assignment := queryAssignment_agrees DAG fallback
  let value (v : V) : Value v :=
    if present : Nodes v then Classical.choose (rooted_another_value atLeastTwo v (assignment v present)) else fallback v
  let reference := rooted_referenceFrom value
  have offReference (v : V) (present : Nodes v) : assignment v present ≠ reference.reference v := by
    change assignment v present ≠ value v
    rw [show value v = Classical.choose (rooted_another_value atLeastTwo v (assignment v present)) from dite_eq_left present]
    exact (Classical.choose_spec (rooted_another_value atLeastTwo v (assignment v present))).symm
  obtain ⟨left, right, ⟨leftRoots, leftWeights⟩, ⟨rightRoots, rightWeights⟩, leftRows, rightRows, supplied, contrast⟩ :=
    unavailable_consistent_district_assignment_counterpair_with_rational_weights experimentNodes (rooted_finite_enumerated V)
      reference (rooted_another_value atLeastTwo) symmetric atLeastTwo DAG assignment agrees offReference
      fallback symbolicConsistency district unavailable
  obtain ⟨represents, ancestral⟩ := normalized_canonical_dag atoms consistent unique
  exact ⟨RecordTermEmbedding.extension (RecordDomains.shape graph Value) DAG assignment fallback,
    positive_recorded_counterpairs_from_assignment_with_rational_weights experimentNodes DAG assignment fallback
      atoms consistent represents agrees ancestral
      left right leftRoots rightRoots leftWeights rightWeights leftRows rightRows supplied contrast⟩

#print axioms canonical_unavailable_district_counterpair_with_rational_weights

end CtfLean.CanonicalUnavailableDistrict
