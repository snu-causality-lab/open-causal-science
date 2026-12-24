import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.Identification
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteLists
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SourceCoordinates

/-! Tian district recovery from ordinary kernel prefixes, for finite
weighted SCMs. Prefix kernels are obtained by deleting directed sinks. -/

namespace CtfLean.DistrictRecovery

open WorldTerms KernelSemantics KernelFactorization SinkKernels FiniteExogenous
open Lean.Grind

universe u v w z b e
variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {graph : Graph Var} {Weight : Type}

/-- A reverse topological list of the random variables, with no repetitions. -/
inductive SinkOrder (graph : Graph Var) : List Var → Prop
  | nil : SinkOrder graph []
  | cons {x : Var} {xs : List Var} : x ∉ xs →
    IsSink graph (fun y => y ∈ x :: xs) x → SinkOrder graph xs → SinkOrder graph (x :: xs)

theorem SinkOrder.of_ranked {nodes : List Var} (nodup : nodes.Nodup)
    (ranked : nodes.Pairwise (fun earlier later => graph.rank later ≤ graph.rank earlier)) :
    SinkOrder graph nodes := by
  induction nodes with
  | nil => exact .nil
  | cons head rest ih =>
    obtain ⟨notInTail, tailNodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨lowerRanks, tailRanked⟩ := List.pairwise_cons.mp ranked
    refine .cons notInTail ⟨List.mem_cons_self, ?_⟩ (ih tailNodup tailRanked)
    intro x hx edge
    have lower : graph.rank x ≤ graph.rank head := by
      rcases List.mem_cons.mp hx with same | later
      · simpa only [same] using Nat.le_refl (graph.rank head)
      · exact lowerRanks x later
    exact (Nat.not_lt_of_ge lower) (graph.parentBefore edge)

theorem exists_sinkOrder (variables : Enumerated Var) (retained : Var → Prop) :
    ∃ nodes, SinkOrder graph nodes ∧ ∀ x, x ∈ nodes ↔ retained x := by
  obtain ⟨entries, complete⟩ := variables
  obtain ⟨nodes, nodup, ranked, cover⟩ :=
    FiniteLists.ranked_selection entries complete retained graph.rank
  exact ⟨nodes, SinkOrder.of_ranked nodup ranked, cover⟩

private theorem erase_head {head : Var} {rest : List Var} (h : head ∉ rest) :
    erase (fun y => y ∈ head :: rest) head = fun y => y ∈ rest := by
  funext y
  apply propext
  constructor
  · rintro ⟨hy, different⟩
    exact (List.mem_cons.mp hy).resolve_left different
  · intro hy
    exact ⟨List.mem_cons_of_mem _ hy, fun eq => h (eq ▸ hy)⟩

/-- Sum the head dimension of a reverse topological list. The formula
uses only the full input kernel with altered values in that dimension. -/
theorem kernel_tail_from_head [Semiring Weight] [LE Weight] [Std.IsPreorder Weight]
    [OrderedAdd Weight] (model : Model Value Exo graph) (law : FiniteLaw Exo Weight)
    {head : Var} {rest : List Var} (h : head ∉ rest)
    (sink : IsSink graph (fun y => y ∈ head :: rest) head)
    (values : List (Value head)) (nodup : values.Nodup) (all : ∀ a, a ∈ values)
    (row : Valuation Value) :
    kernelMass model law (fun y => y ∈ rest) row =
      (values.map (fun a => kernelMass model law (fun y => y ∈ head :: rest)
        (setValue row head a))).sum := by
  simpa only [erase_head h] using
    kernelMass_erase_sink_eq_sum model law (fun y => y ∈ head :: rest) head sink values nodup all row

/-- Product of successive prefix ratios for vertices belonging to the given
district. The list is largest prefix first, so the telescoping product is reversed. -/
noncomputable def districtRatios [Mul Weight] [Div Weight] [One Weight]
    (kernelAt : List Var → Weight) (district : Var → Prop) : List Var → Weight
  | [] => 1
  | head :: rest =>
    letI := Classical.propDecidable
    (if district head then kernelAt (head :: rest) / kernelAt rest else 1) *
      districtRatios kernelAt district rest

private theorem within_cons_of_excluded (inside : Var → Prop) {head : Var} {rest : List Var}
    (excluded : ¬ inside head) :
    (fun x => x ∈ head :: rest ∧ inside x) = (fun x => x ∈ rest ∧ inside x) := by
  funext x
  apply propext
  constructor
  · intro h
    exact ⟨(List.mem_cons.mp h.1).resolve_left (fun eq => excluded (eq ▸ h.2)), h.2⟩
  · intro h
    exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩

section District

variable [Field Weight] [LE Weight]

variable (localModel : LocalModel Value Exo graph) (law : FiniteLaw Exo Weight)
variable (bidirected : Var → Var → Prop)
variable (compatible : ∀ left right, Nonadjacent bidirected left right →
  Independent (mass law) (localModel.stateBlock left) (localModel.stateBlock right))
variable (district : Var → Prop) (row : Valuation Value)

include compatible in
private theorem prefix_factor (nodes : List Var)
    (separated : Nonadjacent bidirected (fun x => x ∈ nodes ∧ district x)
      (fun x => x ∈ nodes ∧ ¬ district x)) :
    kernelMass localModel.toModel law (fun x => x ∈ nodes) row =
      kernelMass localModel.toModel law (fun x => x ∈ nodes ∧ district x) row *
      kernelMass localModel.toModel law (fun x => x ∈ nodes ∧ ¬ district x) row := by
  have cover : (fun x => x ∈ nodes) =
      (fun x => (x ∈ nodes ∧ district x) ∨ (x ∈ nodes ∧ ¬ district x)) := by
    funext x
    apply propext
    constructor
    · intro hx
      by_cases hd : district x
      · exact Or.inl ⟨hx, hd⟩
      · exact Or.inr ⟨hx, hd⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  exact congrArg (fun s => kernelMass localModel.toModel law s row) cover |>.trans
    (kernelMass_split localModel law _ _ row (compatible _ _ separated))

include compatible in
/-- The prefix-ratio formula recovers the ordinary kernel of a separated
district. Positivity comes from the observational cell at the full row. -/
theorem districtRatios_eq_kernel [LT Weight] [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight]
    [OrderedAdd Weight] (positive : observedMass localModel.toModel law row > 0)
    (nodes : List Var)
    (separated : Nonadjacent bidirected (fun x => x ∈ nodes ∧ district x)
      (fun x => x ∈ nodes ∧ ¬ district x)) :
    districtRatios (fun earlier => kernelMass localModel.toModel law (fun x => x ∈ earlier) row)
      district nodes =
      kernelMass localModel.toModel law (fun x => x ∈ nodes ∧ district x) row := by
  classical
  induction nodes with
  | nil =>
    have empty : (fun x => x ∈ ([] : List Var) ∧ district x) = unionOf [] := by
      funext x
      simp [unionOf]
    rw [districtRatios, empty, kernelMass_factorization localModel law bidirected compatible
      [] List.Pairwise.nil row]
    rfl
  | cons head rest ih =>
    have tail : Nonadjacent bidirected (fun x => x ∈ rest ∧ district x)
        (fun x => x ∈ rest ∧ ¬ district x) := by
      constructor
      · rintro x ⟨_, hx⟩ ⟨_, hn⟩
        exact hn hx
      · rintro x y ⟨hx, hxd⟩ ⟨hy, hyd⟩
        exact separated.2 x y ⟨List.mem_cons_of_mem _ hx, hxd⟩
          ⟨List.mem_cons_of_mem _ hy, hyd⟩
    rw [districtRatios, ih tail]
    by_cases member : district head
    · rw [ite_eq_left member, prefix_factor localModel law bidirected compatible district row _ separated,
        prefix_factor localModel law bidirected compatible district row _ tail,
        within_cons_of_excluded (fun x => ¬ district x) (fun hn => hn member)]
      have outsideNonzero := (Std.ne_of_lt (positive_kernel_of_positive_observation
        localModel.toModel law (fun x => x ∈ rest ∧ ¬ district x) row positive)).symm
      have insideNonzero := (Std.ne_of_lt (positive_kernel_of_positive_observation
        localModel.toModel law (fun x => x ∈ rest ∧ district x) row positive)).symm
      let outside := kernelMass localModel.toModel law (fun x => x ∈ rest ∧ ¬ district x) row
      let upper := kernelMass localModel.toModel law (fun x => x ∈ head :: rest ∧ district x) row
      let lower := kernelMass localModel.toModel law (fun x => x ∈ rest ∧ district x) row
      change (upper * outside) / (lower * outside) * lower = upper
      rw [CommSemiring.mul_comm upper outside, CommSemiring.mul_comm lower outside,
        CtfLean.cancel_common_factor outside upper lower outsideNonzero, Field.div_mul_cancel insideNonzero]
    · rw [ite_eq_right member, Semiring.one_mul, within_cons_of_excluded district member]

end District

/-- Equality of an input kernel implies equality of the full prefix-ratio
expression for each district of its retaining graph. -/
theorem districtRatios_agree_from_supplied_kernel {Other : Type z}
    [Field Weight] [LE Weight] [Std.IsPreorder Weight] [OrderedAdd Weight]
    (first : Model Value Exo graph) (second : Model Value Other graph)
    (firstLaw : FiniteLaw Exo Weight) (secondLaw : FiniteLaw Other Weight)
    (values : ∀ x, List (Value x)) (nodup : ∀ x, (values x).Nodup)
    (all : ∀ x a, a ∈ values x) (district : Var → Prop)
    {nodes : List Var} (order : SinkOrder graph nodes)
    (agree : ∀ row, kernelMass first firstLaw (fun x => x ∈ nodes) row =
      kernelMass second secondLaw (fun x => x ∈ nodes) row) (row : Valuation Value) :
    districtRatios (fun earlier => kernelMass first firstLaw (fun x => x ∈ earlier) row)
        district nodes =
      districtRatios (fun earlier => kernelMass second secondLaw (fun x => x ∈ earlier) row)
        district nodes := by
  classical
  induction order with
  | nil => rfl
  | @cons head rest notInTail sink tail ih =>
    have agreeTail (r : Valuation Value) :
        kernelMass first firstLaw (fun x => x ∈ rest) r =
          kernelMass second secondLaw (fun x => x ∈ rest) r := by
      rw [kernel_tail_from_head first firstLaw notInTail sink (values head) (nodup head) (all head),
        kernel_tail_from_head second secondLaw notInTail sink (values head) (nodup head) (all head)]
      simp only [agree]
    rw [districtRatios, districtRatios, agree row, agreeTail row, ih agreeTail]

/-- One justified operation on ordinary kernels. Vertex lists can be
reordered, a directed sink can be marginalized, or a separated district
can be restricted by the Tian formula. -/
inductive KernelMove (graph : Graph Var) (bidirected : Var → Var → Prop) :
    List Var → List Var → Prop
  | reorder {start into : List Var} : (∀ x, x ∈ start ↔ x ∈ into) → KernelMove graph bidirected start into
  | sink {head : Var} {rest : List Var} : head ∉ rest →
      IsSink graph (fun x => x ∈ head :: rest) head → KernelMove graph bidirected (head :: rest) rest
  | district {start into : List Var} : SinkOrder graph start →
      (∀ x, x ∈ into → x ∈ start) →
      Nonadjacent bidirected (fun x => x ∈ into) (fun x => x ∈ start ∧ x ∉ into) →
      KernelMove graph bidirected start into

inductive KernelPath (graph : Graph Var) (bidirected : Var → Var → Prop) :
    List Var → List Var → Prop
  | refl (nodes : List Var) : KernelPath graph bidirected nodes nodes
  | step : KernelMove graph bidirected start next → KernelPath graph bidirected next into →
      KernelPath graph bidirected start into

theorem KernelPath.append {bidirected : Var → Var → Prop} {start middle finish : List Var}
    (before : KernelPath graph bidirected start middle)
    (after : KernelPath graph bidirected middle finish) : KernelPath graph bidirected start finish := by
  induction before with
  | refl => exact after
  | step move _ ih => exact .step move (ih after)

section Agreement
open SourceCoordinates

variable [Field Weight] [LE Weight] [LT Weight]

variable {Other : Type z} {bidirected : Var → Var → Prop}
variable (first : LocalModel Value Exo graph) (second : LocalModel Value Other graph)
variable (firstLaw : FiniteLaw Exo Weight) (secondLaw : FiniteLaw Other Weight)
variable (firstCompatible : ∀ left right, Nonadjacent bidirected left right →
  Independent (mass firstLaw) (first.stateBlock left) (first.stateBlock right))
variable (secondCompatible : ∀ left right, Nonadjacent bidirected left right →
  Independent (mass secondLaw) (second.stateBlock left) (second.stateBlock right))
variable (firstPositive : ∀ row, observedMass first.toModel firstLaw row > 0)
variable (secondPositive : ∀ row, observedMass second.toModel secondLaw row > 0)
variable (values : ∀ x, List (Value x)) (nodup : ∀ x, (values x).Nodup)
variable (all : ∀ x a, a ∈ values x)

include firstCompatible secondCompatible firstPositive secondPositive nodup all in
theorem kernel_agreement_step
    [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight] [OrderedAdd Weight] {start into : List Var}
    (move : KernelMove graph bidirected start into)
    (agree : ∀ row, kernelMass first.toModel firstLaw (fun x => x ∈ start) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ start) row) :
    ∀ row, kernelMass first.toModel firstLaw (fun x => x ∈ into) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ into) row := by
  intro row
  cases move with
  | reorder same =>
    have h : (fun x => x ∈ start) = (fun x => x ∈ into) := funext fun x => propext (same x)
    rw [← h, agree row]
  | @sink head rest notInTail isSink =>
    rw [kernel_tail_from_head first.toModel firstLaw notInTail isSink (values head) (nodup head)
      (all head), kernel_tail_from_head second.toModel secondLaw notInTail isSink (values head)
      (nodup head) (all head)]
    simp only [agree]
  | @district start into order included separated =>
    have inside : (fun x => x ∈ start ∧ x ∈ into) = (fun x => x ∈ into) := by
      funext x
      exact propext ⟨fun h => h.2, fun h => ⟨included x h, h⟩⟩
    have hSeparated : Nonadjacent bidirected (fun x => x ∈ start ∧ x ∈ into)
        (fun x => x ∈ start ∧ x ∉ into) := by
      rw [inside]
      exact separated
    have firstRatio := districtRatios_eq_kernel first firstLaw bidirected firstCompatible
      (fun x => x ∈ into) row (firstPositive row) start hSeparated
    have secondRatio := districtRatios_eq_kernel second secondLaw bidirected secondCompatible
      (fun x => x ∈ into) row (secondPositive row) start hSeparated
    rw [inside] at firstRatio secondRatio
    exact firstRatio.symm.trans ((districtRatios_agree_from_supplied_kernel first.toModel
      second.toModel firstLaw secondLaw values nodup all (fun x => x ∈ into) order agree row).trans
      secondRatio)

include firstCompatible secondCompatible firstPositive secondPositive nodup all in
theorem kernel_agreement_along_path
    [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight] [OrderedAdd Weight] {start into : List Var}
    (path : KernelPath graph bidirected start into)
    (agree : ∀ row, kernelMass first.toModel firstLaw (fun x => x ∈ start) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ start) row) :
    ∀ row, kernelMass first.toModel firstLaw (fun x => x ∈ into) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ into) row := by
  induction path with
  | refl => exact agree
  | step move _ ih =>
    exact ih (kernel_agreement_step first second firstLaw secondLaw firstCompatible
      secondCompatible firstPositive secondPositive values nodup all move agree)

include firstCompatible secondCompatible firstPositive secondPositive in
/-- Complete input kernels distinguish exactly the corner coordinates once
the supplied block system has sink closure, experiment partitions and
recovery paths. The graph construction of these data is a separate lemma. -/
theorem supplied_kernels_eq_iff_corner_eq
    [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight] [OrderedAdd Weight] {Block : Type b} {Experiment : Type e}
    (system : BlockSystem Block graph bidirected) (reference : ReferenceValues Value)
    (experimentNodes : Experiment → List Var) (parts : Experiment → List Block)
    (cover : ∀ q, unionOf ((parts q).map system.members) = fun x => x ∈ experimentNodes q)
    (separated : ∀ q, ((parts q).map system.members).Pairwise (Nonadjacent bidirected))
    (reachable : ∀ block, ∃ q nodes, ((fun x => x ∈ nodes) = system.members block) ∧
      KernelPath graph bidirected (experimentNodes q) nodes) :
    (∀ q row, kernelMass first.toModel firstLaw (fun x => x ∈ experimentNodes q) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ experimentNodes q) row) ↔
    (∀ block row, (∀ x ∈ system.sinks block, row x ≠ reference.reference x) →
      kernelMass first.toModel firstLaw (system.members block) row =
        kernelMass second.toModel secondLaw (system.members block) row) := by
  constructor
  · intro agree block row _
    obtain ⟨q, nodes, members, path⟩ := reachable block
    have equal := kernel_agreement_along_path first second firstLaw secondLaw firstCompatible
      secondCompatible firstPositive secondPositive (fun x => reference.reference x :: reference.other x)
      (fun x => List.nodup_cons.mpr ⟨reference.excludesReference x, reference.distinct x⟩)
      (fun x a => by
        by_cases atReference : a = reference.reference x
        · exact List.mem_cons.mpr (Or.inl atReference)
        · exact List.mem_cons_of_mem _ (reference.includesAllOthers x a atReference))
      path (agree q) row
    rwa [members] at equal
  · intro agree
    exact supplied_kernels_eq_of_corner_eq system first second firstLaw secondLaw firstCompatible
      secondCompatible reference agree (fun q x => x ∈ experimentNodes q) parts cover separated

end Agreement

#print axioms districtRatios_eq_kernel
#print axioms districtRatios_agree_from_supplied_kernel
#print axioms kernel_agreement_along_path
#print axioms supplied_kernels_eq_iff_corner_eq

end CtfLean.DistrictRecovery
