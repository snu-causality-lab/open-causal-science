import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UnavailableTauCellWitness
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGEvaluation

/-! A contrast in one unavailable consistent district kernel changes the
mass of the entire chosen assignment to the typed term DAG. -/

namespace CtfLean.UnavailableAssignmentContrast

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates UnavailableTauCellWitness

private theorem list_product_positive {A : Type*} (list : List A) (f : A → ℝ)
    (positive : ∀ x ∈ list, 0 < f x) :
    0 < (list.map f).prod := by
  induction list with
  | nil => exact zero_lt_one
  | cons x rest ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_pos (positive x List.mem_cons_self)
      (ih (fun y member => positive y (List.mem_cons_of_mem _ member)))

variable {V : Type} {Value : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable {retained : V → Prop}

private abbrev SCM (Value : V → Type) (graph : WorldTerms.Graph V) (bidirected : V → V → Prop) :=
  RealWeights.PositiveModel.{0,0} Value graph bidirected

theorem assignment_contrast_of_one_kernel_change
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment) (fallback : Valuation Value)
    (first second : SCM Value graph bidirected)
    (blocks : List (V → Prop)) (separated : blocks.Pairwise (Nonadjacent bidirected))
    (cover : ∀ v, retained v ↔ unionOf blocks v)
    (consistent : ∀ block ∈ blocks, SymbolicallyConsistent dag block)
    {target : V → Prop} (listed : target ∈ blocks)
    (changeTarget : kernelMass first.mechanism.toModel first.law target (fullRow dag target assignment fallback) ≠
      kernelMass second.mechanism.toModel second.law target (fullRow dag target assignment fallback))
    (sameDisjoint : ∀ other : V → Prop, (∀ v, other v → ¬ target v) → ∀ row,
      kernelMass first.mechanism.toModel first.law other row =
        kernelMass second.mechanism.toModel second.law other row) :
    mass first.law (dag.assignmentHolds first.mechanism.toModel assignment) ≠
      mass second.law (dag.assignmentHolds second.mechanism.toModel assignment) := by
  let left (block : V → Prop) :=
    kernelMass first.mechanism.toModel first.law block (fullRow dag block assignment fallback)
  let right (block : V → Prop) :=
    kernelMass second.mechanism.toModel second.law block (fullRow dag block assignment fallback)
  have positive (block : V → Prop) : 0 < left block :=
    positive_kernel_of_positive_observation first.mechanism.toModel first.law block _ (first.positive _)
  have firstProduct : mass first.law (dag.assignmentHolds first.mechanism.toModel assignment) =
      (blocks.map left).prod :=
    assignment_mass_eq_kernel_product dag first.mechanism first.law bidirected first.independent
      blocks separated cover consistent assignment agrees fallback
  have secondProduct : mass second.law (dag.assignmentHolds second.mechanism.toModel assignment) =
      (blocks.map right).prod :=
    assignment_mass_eq_kernel_product dag second.mechanism second.law bidirected second.independent
      blocks separated cover consistent assignment agrees fallback
  obtain ⟨before, after, split⟩ := List.append_of_mem listed
  have everyApart := List.pairwise_append.mp (show (before ++ target :: after).Pairwise
      (Nonadjacent bidirected) from split ▸ separated)
  have beforeEq : (before.map left).prod = (before.map right).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro other present
    have apart := everyApart.2.2 other present target List.mem_cons_self
    exact sameDisjoint other apart.1 _
  have afterEq : (after.map left).prod = (after.map right).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro other present
    have apart := (List.pairwise_cons.mp everyApart.2.1).1 other present
    exact sameDisjoint other (fun v inOther inTarget => apart.1 v inTarget inOther) _
  intro equal
  have products := firstProduct.symm.trans (equal.trans secondProduct)
  rw [split] at products
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ← beforeEq, ← afterEq]
    at products
  exact changeTarget (mul_right_cancel₀ (ne_of_gt (list_product_positive after left (fun x _ => positive x)))
    (mul_left_cancel₀ (ne_of_gt (list_product_positive before left (fun x _ => positive x))) products))

private theorem districts_share_eq {G : IntrinsicSinks.Graph V} {R C D : V → Prop}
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

private theorem district_in_list {G : IntrinsicSinks.Graph V} {R target : V → Prop}
    (blocks : List (V → Prop)) (actual : ∀ block ∈ blocks, District G R block)
    (cover : unionOf blocks = R) (district : District G R target) : target ∈ blocks := by
  obtain ⟨root, rootIn, fromRoot⟩ := district
  have inTarget := (fromRoot root).mpr ⟨rootIn, Walk.refl _⟩
  have inUnion : unionOf blocks root := cover.symm ▸ rootIn
  obtain ⟨found, listed, present⟩ := inUnion
  have same := districts_share_eq ⟨root, rootIn, fromRoot⟩ (actual found listed) inTarget present
  exact same.symm ▸ listed

variable [Fintype V] [DecidableEq V]
variable [∀ x, Fintype (Value x)] [∀ x, DecidableEq (Value x)]
variable [∀ x, Fintype (ResponseTable Value graph x)]
variable [∀ x, DecidableEq (ResponseTable Value graph x)]

/-- The selected complete assignment is a genuine counterexample on the
provided kernels when one of its consistent districts is unavailable. -/
theorem unavailable_consistent_district_assignment_counterpair {Experiment : Type}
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
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      mass first.law (dag.assignmentHolds first.mechanism.toModel assignment) ≠
        mass second.law (dag.assignmentHolds second.mechanism.toModel assignment) := by
  obtain ⟨entries, complete⟩ := vertices
  obtain ⟨blocks, actual, cover, separated⟩ :=
    districts_exist entries complete (ambient graph bidirected) retained
  have listed := district_in_list blocks actual cover district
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
  obtain ⟨first, second, supplied, contrast, sameOther⟩ :=
    unavailable_district_kernel_counterpair experimentNodes ⟨entries, complete⟩ reference different
      symmetric atLeastTwo district unavailable row nonreference
  refine ⟨first, second, supplied, ?_⟩
  exact assignment_contrast_of_one_kernel_change dag assignment agrees fallback first second blocks
    separated (fun v => Iff.of_eq (congrFun cover.symm v))
    (fun block member => consistent block (actual block member)) listed contrast sameOther

#print axioms assignment_contrast_of_one_kernel_change
#print axioms unavailable_consistent_district_assignment_counterpair

end CtfLean.UnavailableAssignmentContrast
