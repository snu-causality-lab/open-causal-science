import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SinkKernels

/-! Reconstruction of ordinary kernel cells from non-reference sink cells and
smaller sink marginals (Evidence Appendix E, converse of `lem:source`). -/

namespace CtfLean.SourceCoordinates

open WorldTerms KernelSemantics SinkKernels KernelFactorization FiniteExogenous
open Lean.Grind

universe u v w z b e
variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {graph : Graph Var} {Weight : Type}

structure ReferenceValues (Value : Var → Type v) where
  reference : Valuation Value
  other : (x : Var) → List (Value x)
  distinct : ∀ x, (other x).Nodup
  excludesReference : ∀ x, reference x ∉ other x
  includesAllOthers : ∀ x a, a ≠ reference x → a ∈ other x

private theorem setValue_current (row : Valuation Value) (x : Var) :
    setValue row x (row x) = row := by
  funext y
  by_cases h : y = x
  · subst y
    simp
  · exact setValue_other _ _ h

private theorem reference_cons_other_all (values : ReferenceValues Value) (sink : Var)
    (a : Value sink) : a ∈ values.reference sink :: values.other sink := by
  by_cases h : a = values.reference sink
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons_of_mem _ (values.includesAllOthers _ a h)

/-- Fill one remaining reference-value slice by subtracting all non-reference
cells of the same row from its smaller-kernel marginal. The branch depends
on the named domain value, not any numerical probability. -/
noncomputable def fillReference [Add Weight] [Zero Weight] [Sub Weight]
    (values : ReferenceValues Value)
    (smaller : Var → Valuation Value → Weight) (current : Valuation Value → Weight)
    (sink : Var) (row : Valuation Value) : Weight := by
  classical
  exact if row sink = values.reference sink then
    smaller sink row - ((values.other sink).map (fun a => current (setValue row sink a))).sum
  else current row

theorem fillReference_correct [Ring Weight] [LE Weight] [Std.IsPreorder Weight]
    [OrderedAdd Weight] (model : Model Value Exo graph) (law : FiniteLaw Exo Weight)
    (retained : Var → Prop) (values : ReferenceValues Value) (sink : Var)
    (isSink : IsSink graph retained sink) (otherSinks : List Var) (separate : sink ∉ otherSinks)
    (smaller : Var → Valuation Value → Weight) (current : Valuation Value → Weight)
    (marginal : ∀ row, smaller sink row = kernelMass model law (erase retained sink) row)
    (known : ∀ row, (∀ x ∈ sink :: otherSinks, row x ≠ values.reference x) →
      current row = kernelMass model law retained row)
    (row : Valuation Value) (otherNonref : ∀ x ∈ otherSinks, row x ≠ values.reference x) :
    fillReference values smaller current sink row = kernelMass model law retained row := by
  classical
  unfold fillReference
  by_cases href : row sink = values.reference sink
  · rw [ite_eq_left href, marginal]
    have knownOther (a : Value sink) (ha : a ∈ values.other sink) :
        current (setValue row sink a) = kernelMass model law retained (setValue row sink a) := by
      apply known
      intro x hx
      rcases List.mem_cons.mp hx with atSink | atOther
      · subst x
        rw [setValue_same]
        intro same
        exact values.excludesReference sink (same ▸ ha)
      · have diff : x ≠ sink := fun h => separate (h ▸ atOther)
        rw [setValue_other row a diff]
        exact otherNonref x atOther
    rw [List.map_congr_left knownOther]
    have hSum := kernelMass_erase_sink_eq_sum model law retained sink isSink
      (values.reference sink :: values.other sink)
      (List.nodup_cons.mpr ⟨values.excludesReference sink, values.distinct sink⟩)
      (reference_cons_other_all values sink) row
    rw [List.map_cons, List.sum_cons, ← href, setValue_current] at hSum
    rw [hSum, AddCommGroup.add_sub_cancel]
  · rw [ite_eq_right href]
    apply known
    intro x hx
    rcases List.mem_cons.mp hx with atSink | atOther
    · subst x
      exact href
    · exact otherNonref x atOther

/-- Iterating the reference-slice reconstruction recovers every row on a
finite alphabet once the non-reference cells and single-sink marginals are known. -/
theorem completeCells_correct [Ring Weight] [LE Weight] [Std.IsPreorder Weight]
    [OrderedAdd Weight] (model : Model Value Exo graph) (law : FiniteLaw Exo Weight)
    (retained : Var → Prop) (values : ReferenceValues Value) (sinks : List Var)
    (nodup : sinks.Nodup) (areSinks : ∀ x ∈ sinks, IsSink graph retained x)
    (smaller : Var → Valuation Value → Weight)
    (marginals : ∀ x ∈ sinks, ∀ row, smaller x row = kernelMass model law (erase retained x) row)
    (corners : Valuation Value → Weight)
    (known : ∀ row, (∀ x ∈ sinks, row x ≠ values.reference x) →
      corners row = kernelMass model law retained row) (row : Valuation Value) :
    (sinks.foldl (fillReference values smaller) corners) row = kernelMass model law retained row := by
  induction sinks generalizing corners with
  | nil =>
    exact known row (fun _ hx => False.elim (List.not_mem_nil hx))
  | cons sink rest ih =>
    obtain ⟨separate, restNodup⟩ := List.nodup_cons.mp nodup
    rw [List.foldl_cons]
    exact ih restNodup
      (fun x hx => areSinks x (List.mem_cons_of_mem _ hx))
      (fun x hx => marginals x (List.mem_cons_of_mem _ hx))
      (fillReference values smaller corners sink)
      (fillReference_correct model law retained values sink (areSinks sink List.mem_cons_self)
        rest separate smaller corners (marginals sink List.mem_cons_self) known)

/-- The retained blocks and their sink-deletion decompositions. For the
intrinsic-source application, the index type lists just the supplied
experiments' intrinsic blocks. Closure and the rank decrease are explicit. -/
structure BlockSystem (Block : Type b) (graph : Graph Var)
    (bidirected : Var → Var → Prop) where
  members : Block → Var → Prop
  rank : Block → Nat
  sinks : Block → List Var
  sinkNodup : ∀ block, (sinks block).Nodup
  sinkValid : ∀ block x, x ∈ sinks block → IsSink graph (members block) x
  parts : Block → Var → List Block
  partsCover : ∀ block x, x ∈ sinks block →
    unionOf ((parts block x).map members) = erase (members block) x
  partsSeparated : ∀ block x, x ∈ sinks block →
    ((parts block x).map members).Pairwise (Nonadjacent bidirected)
  partsSmaller : ∀ block x, x ∈ sinks block →
    ∀ part ∈ parts block x, rank part < rank block

section Agreement

variable [Ring Weight] [LE Weight]
variable {Block : Type b} {Other : Type z} {bidirected : Var → Var → Prop}
variable (system : BlockSystem Block graph bidirected)
variable (first : LocalModel Value Exo graph) (second : LocalModel Value Other graph)
variable (firstLaw : FiniteLaw Exo Weight) (secondLaw : FiniteLaw Other Weight)
variable (firstCompatible : ∀ left right, Nonadjacent bidirected left right →
  Independent (mass firstLaw) (first.stateBlock left) (first.stateBlock right))
variable (secondCompatible : ∀ left right, Nonadjacent bidirected left right →
  Independent (mass secondLaw) (second.stateBlock left) (second.stateBlock right))

include firstCompatible secondCompatible

theorem partition_kernel_agreement (blocks : List Block) (retained : Var → Prop)
    (cover : unionOf (blocks.map system.members) = retained)
    (separated : (blocks.map system.members).Pairwise (Nonadjacent bidirected))
    (row : Valuation Value)
    (agree : ∀ block ∈ blocks,
      kernelMass first.toModel firstLaw (system.members block) row =
        kernelMass second.toModel secondLaw (system.members block) row) :
    kernelMass first.toModel firstLaw retained row =
      kernelMass second.toModel secondLaw retained row := by
  rw [← cover,
    kernelMass_factorization first firstLaw bidirected firstCompatible _ separated,
    kernelMass_factorization second secondLaw bidirected secondCompatible _ separated]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left agree]

/-- Agreement of the non-reference cells on a sink-closed block system
implies agreement of all full kernel cells on those blocks. -/
theorem block_kernels_eq_of_corner_eq [Std.IsPreorder Weight] [OrderedAdd Weight] (values : ReferenceValues Value)
    (cornerEq : ∀ block row, (∀ x ∈ system.sinks block, row x ≠ values.reference x) →
      kernelMass first.toModel firstLaw (system.members block) row =
        kernelMass second.toModel secondLaw (system.members block) row) :
    ∀ block row, kernelMass first.toModel firstLaw (system.members block) row =
      kernelMass second.toModel secondLaw (system.members block) row := by
  intro block
  refine (InvImage.wf system.rank Nat.lt_wfRel.wf).induction
    (C := fun b => ∀ row, kernelMass first.toModel firstLaw (system.members b) row =
      kernelMass second.toModel secondLaw (system.members b) row) block ?_
  intro block ih row
  let marginal := fun x r => kernelMass first.toModel firstLaw (erase (system.members block) x) r
  let corner := fun r => kernelMass first.toModel firstLaw (system.members block) r
  have agreeMarginal (x : Var) (hx : x ∈ system.sinks block) (r : Valuation Value) :
      marginal x r = kernelMass second.toModel secondLaw (erase (system.members block) x) r :=
    partition_kernel_agreement system first second firstLaw secondLaw firstCompatible secondCompatible
      (system.parts block x) _ (system.partsCover block x hx) (system.partsSeparated block x hx) r
      (fun part membership => ih part (system.partsSmaller block x hx part membership) r)
  have firstReconstruction := completeCells_correct first.toModel firstLaw (system.members block)
    values (system.sinks block) (system.sinkNodup block) (system.sinkValid block)
    marginal (fun _ _ _ => rfl) corner (fun _ _ => rfl) row
  have secondReconstruction := completeCells_correct second.toModel secondLaw (system.members block)
    values (system.sinks block) (system.sinkNodup block) (system.sinkValid block)
    marginal agreeMarginal corner (cornerEq block) row
  exact firstReconstruction.symm.trans secondReconstruction

/-- The source-coordinate sufficiency direction. Each supplied experiment
kernel has the indicated partition into blocks from the closed system. -/
theorem supplied_kernels_eq_of_corner_eq [Std.IsPreorder Weight] [OrderedAdd Weight] {Experiment : Type e}
    (values : ReferenceValues Value)
    (cornerEq : ∀ block row, (∀ x ∈ system.sinks block, row x ≠ values.reference x) →
      kernelMass first.toModel firstLaw (system.members block) row =
        kernelMass second.toModel secondLaw (system.members block) row)
    (retained : Experiment → Var → Prop) (parts : Experiment → List Block)
    (cover : ∀ q, unionOf ((parts q).map system.members) = retained q)
    (separated : ∀ q, ((parts q).map system.members).Pairwise (Nonadjacent bidirected)) :
    ∀ q row, kernelMass first.toModel firstLaw (retained q) row =
      kernelMass second.toModel secondLaw (retained q) row := by
  intro experiment row
  exact partition_kernel_agreement system first second firstLaw secondLaw firstCompatible
    secondCompatible (parts experiment) (retained experiment) (cover experiment) (separated experiment)
    row (fun block _ => block_kernels_eq_of_corner_eq system first second firstLaw secondLaw
      firstCompatible secondCompatible values cornerEq block row)

end Agreement

#print axioms completeCells_correct
#print axioms supplied_kernels_eq_of_corner_eq

end CtfLean.SourceCoordinates
