import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RepeatedTermCorners
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedAtomDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DuplicateResponseLaw
import Mathlib.Data.Fintype.Sigma
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ReplacementCongruence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalNormalizedDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedFactorProduct
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformEvidenceReduction

/-! The repeated-variable failure of the original named query retains the
strictly positive counterpair's independent private primitive roots. -/

namespace CtfLean.RepeatedTermCountermodels

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open FreshTermDAG RepeatedTermCorners DuplicateResponseLaw CliqueRootRecording RationalWitnessWeights

variable {V : Type} [Fintype V] [DecidableEq V]
variable {graph : Graph V} {Name Node : V → Type}
variable [∀ x, Fintype (Name x)] [∀ x, Fintype (Node x)]

/-- Two distinct terms of the same variable suffice for a counterpair.
All ordinary hard kernels agree, so the witness works for any supplied menu. -/
theorem normalized_repeated_counterpair_with_rational_private_roots (dag : NormalizedDAG Name graph Node)
    (reaches : ReachesQuery dag) (varying : V) (firstNode secondNode : Node varying)
    (different : firstNode ≠ secondNode) (bidirected : V → V → Prop) :
    ∃ first second : RealWeights.PositiveModel.{0, 0} (Alphabet dag) graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      (∀ retained row, kernelMass first.mechanism.toModel first.law retained row =
        kernelMass second.mechanism.toModel second.law retained row) ∧
      mass first.law (Queried dag first.mechanism.toModel) ≠
        mass second.law (Queried dag second.mechanism.toModel) := by
  classical
  let _ : ∀ x : V, Fintype (Alphabet dag x) := fun _ => Fintype.ofFinite _
  let _ : ∀ x : V, Fintype (ResponseTable (Alphabet dag) graph x) := fun _ => Fintype.ofFinite _
  let tables := corners dag firstNode secondNode
  let event : ResponseState (Alphabet dag) graph → Prop :=
    Queried dag (tableModel (Alphabet dag) graph)
  have atCorner (a b : Bool) : event (tables a b) ↔ a = false ∧ b = false := by
    have same : event (tables a b) ↔ Queried dag (cornerModel dag firstNode secondNode a b) () := by
      unfold event Queried
      simp only [tables, corners, term_compression]
    exact same.trans (query_corner_iff dag firstNode secondNode reaches a b)
  have depends : SingleCellDependence tables varying :=
    ⟨fun x other a b => tables_elsewhere dag firstNode secondNode a b x other,
      cell_single_bit dag firstNode secondNode different⟩
  obtain ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, kernels, contrast⟩ :=
    positive_counterpair_of_corners_with_rational_private_roots tables varying depends bidirected event
      ((atCorner false false).mpr ⟨rfl, rfl⟩)
      (fun h => Bool.noConfusion ((atCorner true true).mp h).1)
      (fun h => Bool.noConfusion ((atCorner true false).mp h).1)
      (fun h => Bool.noConfusion ((atCorner false true).mp h).2)
  refine ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, kernels, ?_⟩
  unfold Queried
  simpa only [event, Queried, term_compression] using contrast



omit [∀ x, Fintype (Node x)] in
/-- The repeated-variable construction applies to the actual normalized
atom list when the structural normalization invariant is supplied. -/
theorem normalized_atoms_repeated_counterpair_with_rational_private_roots
    (atoms : List (TermAtom Name graph))
    (unqueried : NormalizedAtomDAG.NoQueriedArgument atoms)
    (coherent : NormalizedAtomDAG.CoherentRoots atoms)
    (onlyMechanismRoots : ∀ atom ∈ atoms, ∃ args, atom.term = .mechanism atom.var args)
    (varying : V) (firstNode secondNode : NormalizedAtomDAG.Node atoms varying)
    (different : firstNode ≠ secondNode) (bidirected : V → V → Prop) :
    let dag := NormalizedAtomDAG.ofAtoms atoms unqueried
    let renamed := atoms.map (NormalizedAtomDAG.renameAtom atoms unqueried)
    ∃ first second : RealWeights.PositiveModel.{0, 0} (Alphabet dag) graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      (∀ retained row, kernelMass first.mechanism.toModel first.law retained row =
        kernelMass second.mechanism.toModel second.law retained row) ∧
      mass first.law (fun state => termEventHolds first.mechanism.toModel state renamed) ≠
        mass second.law (fun state => termEventHolds second.mechanism.toModel state renamed) := by
  classical
  let _ (x : V) : Fintype (NormalizedAtomDAG.Node atoms x) :=
    Fintype.ofList (Classical.choose (NormalizedAtomDAG.nodes_finite atoms
      (Finset.univ : Finset V).toList (fun v => by simp) x))
      (Classical.choose_spec (NormalizedAtomDAG.nodes_finite atoms
        (Finset.univ : Finset V).toList (fun v => by simp) x))
  let dag := NormalizedAtomDAG.ofAtoms atoms unqueried
  obtain ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, kernels, contrast⟩ := normalized_repeated_counterpair_with_rational_private_roots dag
    (NormalizedAtomDAG.every_node_reaches_query_of_coherent atoms unqueried coherent)
    varying firstNode secondNode different bidirected
  refine ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, kernels, ?_⟩
  have queryEq (m : RealWeights.PositiveModel.{0, 0} (Alphabet dag) graph bidirected) :
      Queried dag m.mechanism.toModel =
        fun state => termEventHolds m.mechanism.toModel state
          (atoms.map (NormalizedAtomDAG.renameAtom atoms unqueried)) :=
    funext fun state => propext (NormalizedAtomDAG.queried_iff_normalized_atoms_of_coherent
      atoms unqueried coherent onlyMechanismRoots m.mechanism.toModel state)
  rw [queryEq first, queryEq second] at contrast
  exact contrast

end CtfLean.RepeatedTermCountermodels

namespace CtfLean.RepeatedVariableFailure

open WorldTerms Congruence FiniteExogenous KernelSemantics KernelFactorization
open FreshTermDAG NormalizedComponentAtoms CanonicalTermDAG CanonicalNormalizedDAG
open ComparisonCongruence RenamedNormalization RenamedFactorProduct
open RepeatedTermCountermodels UniformEvidenceReduction TermRatioSemantics CliqueRootRecording RationalWitnessWeights

variable {V : Type} [Fintype V] [DecidableEq V] {Name : V → Type}
variable [∀ x, Fintype (Name x)] {graph : Graph V} {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)
local notation "normal(" atoms ")" => blockAtoms atoms (fun _ => True)

omit [DecidableEq V] [∀ x, Fintype (Name x)] in
private theorem normal_has_unqueried_arguments (atoms : Atoms)
    (consistent : ¬ Inconsistent atoms) :
    NormalizedAtomDAG.NoQueriedArgument normal(atoms) := by
  apply ReplacementCongruence.no_queried_argument (atoms := atoms) (chooseForcedValue_correct consistent)
  intro atom member
  obtain ⟨x, args, a, _, forced, rfl⟩ := (mem_blockAtoms atoms consistent _ atom).mp member
  exact ⟨args, forced, rfl⟩

omit [Fintype V] [DecidableEq V] [∀ x, Fintype (Name x)] in
private theorem rename_term_eq (atoms : Atoms) (unqueried : NormalizedAtomDAG.NoQueriedArgument atoms)
    {x : V} (term : Term Name graph x) :
    NormalizedAtomDAG.renameTerm atoms unqueried term =
      DomainExtension.mapTerm (fun _ a => named (NormalizedAtomDAG.ofAtoms atoms unqueried) a) term := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    simp only [NormalizedAtomDAG.renameTerm, DomainExtension.mapTerm]
    apply congrArg (Term.mechanism x)
    funext p edge
    exact ih p edge

omit [Fintype V] [DecidableEq V] [∀ x, Fintype (Name x)] in
private theorem rename_atom_eq (atoms : Atoms) (unqueried : NormalizedAtomDAG.NoQueriedArgument atoms) :
    NormalizedAtomDAG.renameAtom atoms unqueried =
      renameAtom (fun _ a => named (NormalizedAtomDAG.ofAtoms atoms unqueried) a) := by
  funext atom
  simp only [NormalizedAtomDAG.renameAtom, renameAtom, rename_term_eq]

private noncomputable def repeatedAlphabet (normalized : Atoms)
    (unqueried : NormalizedAtomDAG.NoQueriedArgument normalized) : NamedAlphabet Name := by
  classical
  let _ (x : V) : Fintype (NormalizedAtomDAG.Node normalized x) :=
    Fintype.ofList (Classical.choose (NormalizedAtomDAG.nodes_finite normalized
      (Finset.univ : Finset V).toList (fun v => by simp) x))
      (Classical.choose_spec (NormalizedAtomDAG.nodes_finite normalized
        (Finset.univ : Finset V).toList (fun v => by simp) x))
  let dag := NormalizedAtomDAG.ofAtoms normalized unqueried
  exact ⟨Alphabet dag, fun _ => Fintype.ofFinite _, fun _ => none, fun _ a => named dag a⟩

omit [DecidableEq V] in
private theorem fresh_alphabet_card_le_pool
    (normalized : Atoms) (unqueried : NormalizedAtomDAG.NoQueriedArgument normalized)
    (v : V) (pool : Finset (Term Name graph v))
    (covers : ∀ args, Appears normalized (.mechanism v args) → Term.mechanism v args ∈ pool) :
    Fintype.card ((repeatedAlphabet normalized unqueried).carrier v) ≤
      Fintype.card (Name v) + pool.card + 1 := by
  classical
  let dag := NormalizedAtomDAG.ofAtoms normalized unqueried
  let raw (slot : {node : NormalizedAtomDAG.Node normalized v // dag.requested v node = none}) : ↥pool :=
    ⟨.mechanism v slot.val.val, covers slot.val.val slot.val.property⟩
  have rawInjective : Function.Injective raw := by
    intro first second same
    apply Subtype.ext
    apply Subtype.ext
    have equal := congrArg Subtype.val same
    injection equal
  let names : Name v ↪ Name v := ⟨id, fun _ _ equal => equal⟩
  let encode := names.sumMap ⟨raw, rawInjective⟩
  let _ : Fintype (Alphabet dag v) := (repeatedAlphabet normalized unqueried).finite v
  have comparison := Fintype.card_le_of_injective (Option.map encode)
    (Option.map_injective encode.injective)
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe] at comparison
  exact comparison

private theorem repeated_variable_counterpair_with_alphabet_spec
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : Atoms) (consistent : ¬ Inconsistent atoms)
    (repeated : ¬ OneNodePerVariable normal(atoms))
    (spec : NamedAlphabet Name → Prop)
    (alphabetSpec : ∀ unqueried, spec (repeatedAlphabet normal(atoms) unqueried)) :
    ∃ alphabet : NamedAlphabet Name,
      NamesPreserved alphabet ∧ spec alphabet ∧
      ∃ first second : RealWeights.PositiveModel.{0,0} alphabet.carrier graph bidirected,
        (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
        (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
        RationalRows first.law ∧ RationalRows second.law ∧
        RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
        termProbability first (atoms.map (renameAtom alphabet.interpret)) ≠
          termProbability second (atoms.map (renameAtom alphabet.interpret)) := by
  classical
  let normalized := normal(atoms)
  have unqueried : NormalizedAtomDAG.NoQueriedArgument normalized :=
    normal_has_unqueried_arguments atoms consistent
  have coherent : NormalizedAtomDAG.CoherentRoots normalized := by
    intro x node a b left right
    exact normalized_outputs_agree atoms consistent x (.mechanism x node.val) a b left right
  have duplicate : ∃ (x : V) (left right : NormalizedAtomDAG.Node normalized x), left ≠ right := by
    apply Classical.byContradiction
    intro absent
    apply repeated
    intro x left right leftOccurs rightOccurs
    apply Classical.byContradiction
    intro distinct
    exact absent ⟨x, ⟨left, leftOccurs⟩, ⟨right, rightOccurs⟩, fun equal =>
      distinct (congrArg Subtype.val equal)⟩
  obtain ⟨x, left, right, distinct⟩ := duplicate
  let dag := NormalizedAtomDAG.ofAtoms normalized unqueried
  let names : (x : V) → Name x → Alphabet dag x := fun _ a => named dag a
  let alphabet := repeatedAlphabet normalized unqueried
  have distinctNames : NamesPreserved alphabet := by
    intro v a b equal
    exact Sum.inl.inj (Option.some.inj equal)
  obtain ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, kernels, contrast⟩ :=
    normalized_atoms_repeated_counterpair_with_rational_private_roots normalized unqueried coherent
      (normalized_heads atoms consistent) x left right distinct bidirected
  have sameInputs : RealWeights.supplied experimentNodes first =
      RealWeights.supplied experimentNodes second := by
    funext experiment row
    exact kernels (fun v => v ∈ experimentNodes experiment) row
  have probabilityEq (m : RealWeights.PositiveModel.{0, 0} (Alphabet dag) graph bidirected) :
      termProbability m (atoms.map (renameAtom names)) =
        mass m.law (fun state => termEventHolds m.mechanism.toModel state
          (normalized.map (NormalizedAtomDAG.renameAtom normalized unqueried))) := by
    apply congrArg (mass m.law)
    funext state
    apply propext
    rw [rename_atom_eq]
    have full := renamed_normalized_event_iff names m.mechanism.toModel state
      (chooseForcedValue atoms) consistent (chooseForcedValue_correct consistent)
    have normalizedAt := renamed_block_holds_iff atoms names m.mechanism.toModel state
      consistent (fun _ => True)
    exact full.trans ⟨fun holds => normalizedAt.mpr (fun x args a _ chosen => holds x args a chosen),
      fun holds x args a chosen => normalizedAt.mp holds x args a trivial chosen⟩
  refine ⟨alphabet, distinctNames, alphabetSpec unqueried, first, second, firstRoots, secondRoots, firstRows, secondRows, sameInputs, ?_⟩
  change termProbability first (atoms.map (renameAtom names)) ≠ termProbability second (atoms.map (renameAtom names))
  rw [probabilityEq first, probabilityEq second]
  exact contrast

/-- A graph-uniform unconditional query with repeated mechanism nodes in its
normal form has a positive counterpair agreeing on every supplied experiment. -/
theorem repeated_variable_counterpair_with_rational_private_roots
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : Atoms) (consistent : ¬ Inconsistent atoms)
    (repeated : ¬ OneNodePerVariable normal(atoms)) :
    ∃ alphabet : NamedAlphabet Name,
      NamesPreserved alphabet ∧
      ∃ first second : RealWeights.PositiveModel.{0,0} alphabet.carrier graph bidirected,
        (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
        (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
        RationalRows first.law ∧ RationalRows second.law ∧
        RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
        termProbability first (atoms.map (renameAtom alphabet.interpret)) ≠
          termProbability second (atoms.map (renameAtom alphabet.interpret)) := by
  obtain ⟨alphabet, preserved, _, witness⟩ :=
    repeated_variable_counterpair_with_alphabet_spec experimentNodes bidirected atoms consistent repeated
      (fun _ => True) (fun _ => trivial)
  exact ⟨alphabet, preserved, witness⟩

/-- The repeated-variable witness uses at most all original names, one
fresh value per unqueried mechanism, and the single error value. -/
theorem repeated_variable_counterpair_with_rational_private_roots_bounded
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : Atoms) (consistent : ¬ Inconsistent atoms)
    (repeated : ¬ OneNodePerVariable normal(atoms))
    (pool : ∀ v, Finset (Term Name graph v))
    (covers : ∀ v args, Appears normal(atoms) (.mechanism v args) → Term.mechanism v args ∈ pool v) :
    ∃ alphabet : NamedAlphabet Name,
      NamesPreserved alphabet ∧
      (∀ v, Fintype.card (alphabet.carrier v) ≤ Fintype.card (Name v) + (pool v).card + 1) ∧
      ∃ first second : RealWeights.PositiveModel.{0,0} alphabet.carrier graph bidirected,
        (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
        (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
        RationalRows first.law ∧ RationalRows second.law ∧
        RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
        termProbability first (atoms.map (renameAtom alphabet.interpret)) ≠
          termProbability second (atoms.map (renameAtom alphabet.interpret)) := by
  exact repeated_variable_counterpair_with_alphabet_spec experimentNodes bidirected atoms consistent repeated
    (fun alphabet => ∀ v, Fintype.card (alphabet.carrier v) ≤ Fintype.card (Name v) + (pool v).card + 1)
    (fun unqueried v => fresh_alphabet_card_le_pool normal(atoms) unqueried v (pool v) (covers v))

#print axioms repeated_variable_counterpair_with_rational_private_roots
#print axioms repeated_variable_counterpair_with_rational_private_roots_bounded

end CtfLean.RepeatedVariableFailure
