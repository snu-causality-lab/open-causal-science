import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedNormalization
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedEventFactorization
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermRatioSemantics

/-! Merge the symbolic normal form before choosing the alphabet. Its block
probabilities multiply in every compatible model, including on small domains. -/

namespace CtfLean.RenamedFactorProduct

open WorldTerms FiniteExogenous KernelFactorization
open Congruence ComparisonCongruence RenamedNormalization TaggedNormalizedSupport
open BidirectedCartesianMerge NormalizedHypergraph NormalizedComponentAtoms
open NormalizedProjectionFactors NormalizedEventFactorization
open IndependentResponseFactors RestrictedResponseEventPolynomials TermRatioSemantics
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Name Value : V → Type} {graph : Graph V}
variable (atoms : List (TermAtom Name graph)) (names : ∀ x, Name x → Value x)
variable (bidirected : V → V → Prop)

omit [DecidableEq V] in
theorem renamed_block_holds_iff {Exo : Type} (model : Model Value Exo graph) (state : Exo)
    (consistent : ¬ Inconsistent atoms) (includeRoot : V → Prop) :
    termEventHolds model state ((blockAtoms atoms includeRoot).map (renameAtom names)) ↔
      ∀ (x : V) (args : (p : V) → graph.parent p x → Term Name graph p) (a : Name x),
        includeRoot x → chooseForcedValue atoms (.mechanism x args) = some a →
        (DomainExtension.mapTerm names (normalizeProper (chooseForcedValue atoms)
          (.mechanism x args))).eval model state = names x a := by
  constructor
  · intro accepted x args a included forced
    let atom : TermAtom Name graph := ⟨x, normalizeProper (chooseForcedValue atoms) (.mechanism x args), a⟩
    have listed := (mem_blockAtoms atoms consistent includeRoot atom).mpr
      ⟨x, args, a, included, forced, rfl⟩
    exact accepted _ (List.mem_map.mpr ⟨atom, listed, rfl⟩)
  · intro accepts image present
    obtain ⟨atom, member, rfl⟩ := List.mem_map.mp present
    obtain ⟨x, args, a, included, forced, rfl⟩ :=
      (mem_blockAtoms atoms consistent includeRoot atom).mp member
    exact accepts x args a included forced

theorem renamed_event_iff_factors {Exo : Type} (model : Model Value Exo graph) (state : Exo)
    (consistent : ¬ Inconsistent atoms) :
    termEventHolds model state (atoms.map (renameAtom names)) ↔
      ∀ block ∈ (mergedComponents atoms bidirected).parts,
        termEventHolds model state ((blockAtoms atoms (fun x => x ∈ block)).map (renameAtom names)) := by
  rw [renamed_normalized_event_iff names model state _ consistent (chooseForcedValue_correct consistent)]
  constructor
  · intro normalized block _
    exact (renamed_block_holds_iff atoms names model state consistent _).mpr
      (fun x args a _ chosen => normalized x args a chosen)
  · intro factors x args a chosen
    have active : x ∈ normalVariables (chooseForcedValue atoms) :=
      (mem_normalVariables _ x).mpr ⟨x, args, a, chosen, Or.inl rfl⟩
    let partition := mergedComponents atoms bidirected
    obtain ⟨block, listed, inBlock⟩ := partition.exists_mem active
    exact (renamed_block_holds_iff atoms names model state consistent _).mp
      (factors block listed) x args a inBlock chosen

theorem renamed_factor_table_agreement (consistent : ¬ Inconsistent atoms)
    {block : Finset V} (listed : block ∈ (mergedComponents atoms bidirected).parts)
    (first second : ResponseState Value graph)
    (agree : ∀ v ∈ block, first v = second v) :
    termEventHolds (tableModel Value graph) first
        ((blockAtoms atoms (fun x => x ∈ block)).map (renameAtom names)) ↔
      termEventHolds (tableModel Value graph) second
        ((blockAtoms atoms (fun x => x ∈ block)).map (renameAtom names)) := by
  simp only [renamed_block_holds_iff atoms names _ _ consistent]
  have evalEq (x : V) (args : (p : V) → graph.parent p x → Term Name graph p)
      (a : Name x) (included : x ∈ block) (chosen : chooseForcedValue atoms (.mechanism x args) = some a) :
      let term := DomainExtension.mapTerm names (normalizeProper (chooseForcedValue atoms) (.mechanism x args))
      term.eval (tableModel Value graph) first = term.eval (tableModel Value graph) second := by
    dsimp only
    apply eval_eq_of_mechanism_agreement
    intro v used
    have oldUse := (usesMechanism_rename_iff names v _).mp used
    refine agree v ?_
    exact (mechanism_in_block_iff_root_in_block atoms (mergedComponents atoms bidirected)
      (base_refines_merge _ bidirected) listed args chosen oldUse).mpr included
  exact ⟨fun all x args a included chosen =>
    (evalEq x args a included chosen).symm.trans (all x args a included chosen),
    fun all x args a included chosen =>
    (evalEq x args a included chosen).trans (all x args a included chosen)⟩

theorem renamed_projection_iff_block_atoms (consistent : ¬ Inconsistent atoms)
    (nonempty : ∃ tables, tableEvent (atoms.map (renameAtom names)) tables)
    {block : Finset V} (listed : block ∈ (mergedComponents atoms bidirected).parts)
    (tables : ResponseState Value graph) :
    EventFactorCoarsening.projectedEvent (tableEvent (atoms.map (renameAtom names))) block
        (restrictTables block tables) ↔
      tableEvent ((blockAtoms atoms (fun v => v ∈ block)).map (renameAtom names)) tables := by
  classical
  let partition := mergedComponents atoms bidirected
  let model := tableModel Value graph
  constructor
  · rintro ⟨source, accepted, projection⟩
    have factor := (renamed_event_iff_factors atoms names bidirected model source consistent).mp
      accepted block listed
    exact (renamed_factor_table_agreement atoms names bidirected consistent listed source tables
      (fun v member => congrFun projection ⟨v, member⟩)).mp factor
  · intro acceptedBlock
    obtain ⟨source, accepted⟩ := nonempty
    let combined : ResponseState Value graph := fun v => if v ∈ block then tables v else source v
    refine ⟨combined, ?_, funext fun v => ite_eq_left v.property⟩
    apply (renamed_event_iff_factors atoms names bidirected model combined consistent).mpr
    intro other member
    by_cases same : other = block
    · subst other
      exact (renamed_factor_table_agreement atoms names bidirected consistent listed combined tables
        (fun _ hv => ite_eq_left hv)).mpr acceptedBlock
    · have apart : Disjoint other block := partition.disjoint member listed same
      have agrees (v : V) (hv : v ∈ other) : combined v = source v :=
        ite_eq_right (Finset.disjoint_left.mp apart hv)
      exact (renamed_factor_table_agreement atoms names bidirected consistent member combined source
        agrees).mpr ((renamed_event_iff_factors atoms names bidirected model source consistent).mp accepted
          other member)

theorem renamed_factor_probability_product (reference : Valuation Value)
    (consistent : ¬ Inconsistent atoms)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (model : RealWeights.PositiveModel.{0, 0} Value graph bidirected) :
    termProbability model (atoms.map (renameAtom names)) =
      ∏ block ∈ (mergedComponents atoms bidirected).parts,
        termProbability model ((blockAtoms atoms (fun v => v ∈ block)).map (renameAtom names)) := by
  classical
  let partition := mergedComponents atoms bidirected
  let lift (block : Finset V) (tables : ResponseSubtuple Value graph block) : ResponseState Value graph :=
    fun v => if member : v ∈ block then tables ⟨v, member⟩ else fun _ => reference v
  let localEvent (block : Finset V) (tables : ResponseSubtuple Value graph block) : Prop :=
    tableEvent ((blockAtoms atoms (fun v => v ∈ block)).map (renameAtom names)) (lift block tables)
  have localIff (block : Finset V) (member : block ∈ partition.parts) (tables : ResponseState Value graph) :
      localEvent block (restrictTables block tables) ↔
        tableEvent ((blockAtoms atoms (fun v => v ∈ block)).map (renameAtom names)) tables := by
    apply renamed_factor_table_agreement atoms names bidirected consistent member
    intro v inBlock
    exact dite_eq_left inBlock
  have separated (first : Finset V) (firstIn : first ∈ partition.parts)
      (second : Finset V) (secondIn : second ∈ partition.parts) (different : first ≠ second) :
      Nonadjacent bidirected (fun v => v ∈ first) (fun v => v ∈ second) := by
    refine ⟨fun v a b => Finset.disjoint_left.mp (partition.disjoint firstIn secondIn different) a b, ?_⟩
    intro v w a b
    have noCross := no_edge_between_distinct_blocks (components (chooseForcedValue atoms)) bidirected
      firstIn secondIn different a b
    exact ⟨noCross, fun reverse => noCross (symmetric w v reverse)⟩
  have eventEq : (fun state => tableEvent (atoms.map (renameAtom names))
      (responseState model.mechanism.toModel state)) =
      fun state => ∀ block ∈ partition.parts,
        localEvent block (restrictTables block (responseState model.mechanism.toModel state)) := by
    funext state
    apply propext
    have factors := renamed_event_iff_factors atoms names bidirected
      (tableModel Value graph) (responseState model.mechanism.toModel state) consistent
    constructor
    · intro holds block member
      exact (localIff block member _).mpr (factors.mp holds block member)
    · intro holds
      exact factors.mpr (fun block member => (localIff block member _).mp (holds block member))
  simp only [termProbability_eq_table_event_mass]
  rw [eventEq, mass_product_of_nonadjacent model.mechanism model.law model.independent
    partition.parts localEvent separated]
  apply Finset.prod_congr rfl
  intro block member
  apply congrArg (mass model.law)
  funext state
  exact propext (localIff block member _)

#print axioms renamed_event_iff_factors
#print axioms renamed_projection_iff_block_atoms
#print axioms renamed_factor_probability_product

end CtfLean.RenamedFactorProduct
