import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinarySuccessAgreement
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelHedgeTransfer
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalFailureCounterpairs

/-! A hedge for an ordinary whole kernel yields a same-diagram
counterpair on that actual kernel, using constant parent rows. -/

namespace CtfLean.PAGOrdinaryKernelHedgeCounterpair

open WorldTerms Congruence ComparisonCongruence NormalizedComponentAtoms CanonicalTermDAG
open FiniteExogenous KernelSemantics KernelFactorization
open RationalFailureCounterpairs TermRatioSemantics RealWeights UniformEvidenceReduction
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open FullPrimitiveWorldSemantics PAGParallelHedgeTransfer PAGOrdinarySuccessAgreement

variable {V : Type} {Value : V → Type} {graph : WorldTerms.Graph V}

def rowTerm (row : Valuation Value) (x : V) : Term Value graph x :=
  .mechanism x (fun p _ => .constant p (row p))

def rowAtom (row : Valuation Value) (x : V) : TermAtom Value graph :=
  ⟨x,rowTerm row x,row x⟩

noncomputable def rowAtoms (row : Valuation Value) (target : Finset V) : List (TermAtom Value graph) :=
  target.toList.map (rowAtom row)

private theorem row_atom_mem (row : Valuation Value) {target : Finset V} {x : V} (inside : x ∈ target) :
    rowAtom (graph := graph) row x ∈ rowAtoms row target :=
  List.mem_map.mpr ⟨x,Finset.mem_toList.mpr inside,rfl⟩

private theorem row_event_iff_parent_constraints {State : Type} (model : Model Value State graph) (state : State)
    (row : Valuation Value) (target : Finset V) :
    termEventHolds model state (rowAtoms row target) ↔
      ∀ x ∈ target, model.mechanism x state (fun p _ => row p) = row x := by
  constructor
  · intro holds x inX
    exact holds (rowAtom row x) (row_atom_mem row inX)
  · intro satisfied atom listed
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp listed
    exact satisfied x (Finset.mem_toList.mp hx)

private theorem row_atoms_consistent (row : Valuation Value) (target : Finset V) :
    ¬ Inconsistent (rowAtoms (graph := graph) row target) := by
  let model : Model Value Unit graph := ⟨fun x _ _ => row x⟩
  intro inconsistent
  exact not_holds_of_inconsistent model () inconsistent
    ((row_event_iff_parent_constraints model () row target).mpr (fun _ _ => rfl))

private theorem constant_has_no_mechanism_subterm {p x : V} {value : Value p}
    {args : (q : V) → graph.parent q x → Term Value graph q}
    (subterm : Subterm (.constant p value) (.mechanism x args)) : False := by
  cases subterm

private theorem appearing_mechanism_is_row_term (row : Valuation Value) (target : Finset V)
    {x : V} {args : (p : V) → graph.parent p x → Term Value graph p}
    (appears : Appears (rowAtoms row target) (.mechanism x args)) :
    x ∈ target ∧ .mechanism x args = rowTerm row x := by
  obtain ⟨atom, listed, part⟩ := appears
  obtain ⟨v, inV, rfl⟩ := List.mem_map.mp listed
  rcases part with within | fromLabel
  · change Subterm (.mechanism v (fun p _ => .constant p (row p))) (.mechanism x args) at within
    cases within with
    | root => exact ⟨Finset.mem_toList.mp inV,rfl⟩
    | argument _ _ inside => exact (constant_has_no_mechanism_subterm inside).elim
  · exact (constant_has_no_mechanism_subterm fromLabel).elim

variable [Fintype V]

private theorem normal_member_iff_row_member (row : Valuation Value) (target : Finset V)
    (atom : TermAtom Value graph) :
    atom ∈ blockAtoms (rowAtoms row target) (fun _ => True) ↔ atom ∈ rowAtoms row target := by
  have consistent := row_atoms_consistent (graph := graph) row target
  constructor
  · intro present
    obtain ⟨x,args,a,_,forced,rfl⟩ := (mem_blockAtoms _ consistent _ atom).mp present
    have derives := (chooseForcedValue_correct consistent (.mechanism x args) a).mp forced
    obtain ⟨inX,exactTerm⟩ := appearing_mechanism_is_row_term row target (derives_appears derives).1
    have fromInput : Derives (rowAtoms row target) (rowTerm (graph := graph) row x) (.constant x (row x)) :=
      .hypothesis (rowAtom row x) (row_atom_mem row inX)
    rw [exactTerm] at derives
    have exactLabel := forced_value_unique consistent derives fromInput
    subst a
    rw [exactTerm]
    exact row_atom_mem row inX
  · intro listed
    obtain ⟨x, inX, rfl⟩ := List.mem_map.mp listed
    have occurs := Derives.hypothesis (rowAtom (graph := graph) row x) (row_atom_mem row (Finset.mem_toList.mp inX))
    have forces := (chooseForcedValue_correct consistent (rowTerm row x) (row x)).mpr occurs
    exact (mem_blockAtoms _ consistent _ _).mpr ⟨x,_,row x,trivial,forces,rfl⟩

theorem normalized_kernel_rows_have_exact_node_support (row : Valuation Value) (target : Finset V) (x : V) :
    HasNode (blockAtoms (rowAtoms (graph := graph) row target) (fun _ => True)) x ↔ x ∈ target := by
  constructor
  · rintro ⟨args,atom,listed,below⟩
    exact (appearing_mechanism_is_row_term row target
      ⟨atom,(normal_member_iff_row_member row target atom).mp listed,below⟩).1
  · intro present
    exact ⟨_,rowAtom row x,
      (normal_member_iff_row_member row target _).mpr (row_atom_mem row present),.inl (.root _)⟩

omit [Fintype V] in
private theorem row_atoms_mass_is_kernel {bidirected : V → V → Prop}
    (model : PositiveModel Value graph bidirected) (row : Valuation Value) (target : Finset V) :
    termProbability model (rowAtoms row target) =
      kernelMass model.mechanism.toModel model.law (· ∈ target) row := by
  classical
  unfold termProbability mass kernelMass
  refine @eventMass_eq_of_equivalence model.State ℝ _ _ _ _ model.law _ _
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
  intro state
  exact (row_event_iff_parent_constraints model.mechanism.toModel state row target).trans
    (@kernel_event_iff_parent_constraints V Value model.State graph model.mechanism.toModel state
      (· ∈ target) (fun _ => Classical.propDecidable _) row).symm

def SameDiagramKernelCounterpair (graph : WorldTerms.Graph V) (bidirected : V → V → Prop)
    (Name : V → Type) (target : Finset V) (namedRow : Valuation Name) : Prop :=
  ∃ alphabet : NamedAlphabet Name, NamesPreserved alphabet ∧
    ∃ first second : PositiveModel.{0,0} alphabet.carrier graph bidirected,
      observedMass first.mechanism.toModel first.law = observedMass second.mechanism.toModel second.law ∧
      kernelMass first.mechanism.toModel first.law (· ∈ target) (fun x => alphabet.interpret x (namedRow x)) ≠
        kernelMass second.mechanism.toModel second.law (· ∈ target) (fun x => alphabet.interpret x (namedRow x))

variable [DecidableEq V]

set_option maxHeartbeats 1900000 in
theorem same_diagram_ordinary_hedge_has_kernel_counterpair [∀ v, Fintype (Value v)]
    {bidirected : V → V → Prop} (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (target : Finset V) (namedRow : Valuation Value)
    {inner outer roots : V → Prop} (hedge : HedgeForests (ambient graph bidirected) inner outer roots)
    (innerStays : ∀ x, inner x → x ∈ target) (outerLost : ∃ x, outer x ∧ x ∉ target) :
    SameDiagramKernelCounterpair graph bidirected Value target namedRow := by
  classical
  let atoms := rowAtoms (graph := graph) namedRow target
  obtain ⟨block,actual,missing⟩ := surviving_inner_hedge_excludes_intrinsic_district hedge innerStays outerLost
  have same : HasNode (blockAtoms atoms (fun _ => True)) = (· ∈ target) :=
    funext fun x => propext (normalized_kernel_rows_have_exact_node_support namedRow target x)
  have rejected : ¬ StructuralSuccess atoms bidirected (observationMenu : Unit → List V) := by
    rintro (impossible | ⟨_,_,_,success⟩)
    · exact row_atoms_consistent namedRow target impossible
    · exact missing (success block (same.symm ▸ actual))
  obtain ⟨alphabet,preserved,first,second,_,_,_,_,shared,contrast⟩ :=
    rejected_structural_query_has_rational_counterpair observationMenu bidirected symmetric atoms rejected
  have actualRow : atoms.map (renameAtom alphabet.interpret) =
      rowAtoms (graph := graph) (fun x => alphabet.interpret x (namedRow x)) target := by
    unfold atoms rowAtoms
    rw [List.map_map]
    rfl
  refine ⟨alphabet,preserved,first,second,?_,?_⟩
  · have sameKernels := congrFun shared ()
    unfold RealWeights.supplied observationMenu at sameKernels
    have scope : (fun x => x ∈ (Finset.univ : Finset V).toList) = (· ∈ (Finset.univ : Finset V)) :=
      funext fun _ => propext Finset.mem_toList
    rw [scope, full_kernel_is_observation, full_kernel_is_observation] at sameKernels
    exact sameKernels
  · rw [actualRow,row_atoms_mass_is_kernel,row_atoms_mass_is_kernel] at contrast
    exact contrast

#print axioms normalized_kernel_rows_have_exact_node_support
#print axioms same_diagram_ordinary_hedge_has_kernel_counterpair

end CtfLean.PAGOrdinaryKernelHedgeCounterpair
