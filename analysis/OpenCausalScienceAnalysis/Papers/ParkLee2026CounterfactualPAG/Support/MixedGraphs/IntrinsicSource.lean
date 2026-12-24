import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicKernelPath

/-! Source-coordinate equality for the actual collection of intrinsic sets
of finitely many or arbitrarily indexed supplied experiments. -/

namespace CtfLean.IntrinsicSource

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous
open DistrictRecovery SourceCoordinates IntrinsicKernelPath
open IntrinsicSinks (District Intrinsic)
open Lean.Grind

variable {Var : Type} {G : IntrinsicSinks.Graph Var} {R : Var → Prop}

private def districtAt (G : IntrinsicSinks.Graph Var) (R : Var → Prop) (root : Var) (x : Var) : Prop :=
  R x ∧ IntrinsicSinks.Walk (IntrinsicSinks.biEdge G R) root x

private theorem district_from_root (root : Var) (retained : R root) :
    District G R (districtAt G R root) := ⟨root, retained, fun _ => Iff.rfl⟩

private theorem district_subset {C : Var → Prop} (district : District G R C) :
    ∀ x, C x → R x := by
  obtain ⟨_, _, members⟩ := district
  exact fun x h => ((members x).mp h).1

private theorem bidirected_walk_reverse {x y : Var}
    (walk : IntrinsicSinks.Walk (IntrinsicSinks.biEdge G R) x y) :
    IntrinsicSinks.Walk (IntrinsicSinks.biEdge G R) y x :=
  walk.reverse (by intro _ _ e; exact ⟨e.2.1, e.1, e.2.2.symm⟩)

private theorem districts_eq_of_shared {C D : Var → Prop} (first : District G R C)
    (second : District G R D) {x : Var} (hc : C x) (hd : D x) : C = D := by
  obtain ⟨a, _, fromA⟩ := first
  obtain ⟨b, _, fromB⟩ := second
  have ab := ((fromA x).mp hc).2.trans (bidirected_walk_reverse ((fromB x).mp hd).2)
  have ba := bidirected_walk_reverse ab
  funext y
  apply propext
  constructor
  · intro hy
    have path := (fromA y).mp hy
    exact (fromB y).mpr ⟨path.1, ba.trans path.2⟩
  · intro hy
    have path := (fromB y).mp hy
    exact (fromA y).mpr ⟨path.1, ab.trans path.2⟩

private theorem distinct_districts_nonadjacent {C D : Var → Prop} (first : District G R C)
    (second : District G R D) (distinct : C ≠ D) :
    Nonadjacent G.bidirected C D := by
  constructor
  · intro x hc hd
    exact distinct (districts_eq_of_shared first second hc hd)
  · intro x y hc hd
    have noEdge (edge : G.bidirected x y ∨ G.bidirected y x) : False := by
      obtain ⟨root, rootRetained, members⟩ := first
      have rx := (members x).mp hc
      have ry := district_subset second y hd
      have path := rx.2.tail (show IntrinsicSinks.biEdge G R x y from ⟨rx.1, ry, edge⟩)
      exact distinct (districts_eq_of_shared ⟨root, rootRetained, members⟩ second ((members y).mpr ⟨ry, path⟩) hd)
    exact ⟨fun h => noEdge (Or.inl h), fun h => noEdge (Or.inr h)⟩

/-- Enumerate the bidirected districts, retaining exactly the selected variables
and separating each pair of different districts. -/
theorem districts_exist (entries : List Var) (all : ∀ x, x ∈ entries)
    (G : IntrinsicSinks.Graph Var) (R : Var → Prop) :
    ∃ districts : List (Var → Prop),
      (∀ C ∈ districts, District G R C) ∧
      unionOf districts = R ∧ districts.Pairwise (Nonadjacent G.bidirected) := by
  classical
  obtain ⟨districts, nodup, same⟩ := FiniteLists.nodup_with_same_members
    ((entries.filter (fun x => decide (R x))).map (districtAt G R))
  have members (C : Var → Prop) (hc : C ∈ districts) : District G R C := by
    obtain ⟨root, hroot, rfl⟩ := List.mem_map.mp ((same C).mp hc)
    exact district_from_root root (of_decide_eq_true (List.mem_filter.mp hroot).2)
  refine ⟨districts, members, ?_, nodup.imp_of_mem ?_⟩
  · funext x
    apply propext
    constructor
    · rintro ⟨C, inDistricts, hx⟩
      exact district_subset (members C inDistricts) x hx
    · intro retained
      refine ⟨districtAt G R x, (same _).mpr (List.mem_map.mpr ⟨x, ?_, rfl⟩),
        retained, .refl x⟩
      exact List.mem_filter.mpr ⟨all x, decide_eq_true retained⟩
  · intro C D hc hd different
    exact distinct_districts_nonadjacent (members C hc) (members D hd) different

private noncomputable def cardinalityOn (entries : List Var) (chosen : Var → Prop) : Nat := by
  classical
  exact (entries.filter (fun x => decide (chosen x))).length

private theorem cardinalityOn_decreases (entries : List Var) {smaller larger : Var → Prop}
    (subset : ∀ x, smaller x → larger x) {missing : Var}
    (inEntries : missing ∈ entries) (inLarger : larger missing) (notInSmaller : ¬ smaller missing) :
    cardinalityOn entries smaller < cardinalityOn entries larger := by
  classical
  unfold cardinalityOn
  let large := entries.filter fun x => decide (larger x)
  have hFiltered : (entries.filter fun x => decide (smaller x)) =
      large.filter (fun x => decide (smaller x)) := by
    simp only [large, List.filter_filter]
    apply congrArg (fun p => entries.filter p)
    funext x
    by_cases hx : smaller x
    · simp [hx, subset x hx]
    · simp [hx]
  rw [hFiltered]
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro same
  have allSmaller := List.length_filter_eq_length_iff.mp same
  have hMem : missing ∈ large := List.mem_filter.mpr ⟨inEntries, decide_eq_true inLarger⟩
  exact notInSmaller (of_decide_eq_true (allSmaller missing hMem))

private theorem districts_supported (entries : List Var) (all : ∀ x, x ∈ entries)
    (G : IntrinsicSinks.Graph Var) (R : Var → Prop) (supported : (Var → Prop) → Prop)
    (includeDistrict : ∀ C, District G R C → supported C) :
    ∃ blocks : List (Subtype supported),
      (∀ b ∈ blocks, District G R b.val) ∧
      unionOf (blocks.map Subtype.val) = R ∧
      (blocks.map Subtype.val).Pairwise (Nonadjacent G.bidirected) := by
  obtain ⟨districts, actual, covers, separated⟩ := districts_exist entries all G R
  let lift (d : {x // x ∈ districts}) : Subtype supported :=
    ⟨d.val, includeDistrict d.val (actual d.val d.property)⟩
  have projections : (districts.attach.map lift).map Subtype.val = districts := by
    simp only [List.map_map]
    exact List.attach_map_subtype_val districts
  refine ⟨districts.attach.map lift, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    exact actual d.val d.property
  · rwa [projections]
  · rwa [projections]

section ActualSources

variable {graph : WorldTerms.Graph Var} {bidirected : Var → Var → Prop}
variable {Experiment : Type}
variable (experimentNodes : Experiment → List Var)

def IsSuppliedIntrinsic (graph : WorldTerms.Graph Var) (bidirected : Var → Var → Prop)
    (experimentNodes : Experiment → List Var) (block : Var → Prop) : Prop :=
  ∃ q, Intrinsic (ambient graph bidirected) (fun x => x ∈ experimentNodes q) block

abbrev SuppliedBlock (graph : WorldTerms.Graph Var) (bidirected : Var → Var → Prop)
    (experimentNodes : Experiment → List Var) :=
  Subtype (IsSuppliedIntrinsic graph bidirected experimentNodes)

private theorem sink_parts_supported (entries : List Var) (all : ∀ x, x ∈ entries)
    (block : SuppliedBlock graph bidirected experimentNodes)
    (sink : Var) (isSink : SinkKernels.IsSink graph block.val sink) :
    ∃ blocks : List (SuppliedBlock graph bidirected experimentNodes),
      (∀ b ∈ blocks, District (ambient graph bidirected) (SinkKernels.erase block.val sink) b.val) ∧
      unionOf (blocks.map Subtype.val) = SinkKernels.erase block.val sink ∧
      (blocks.map Subtype.val).Pairwise (Nonadjacent bidirected) := by
  apply districts_supported entries all (ambient graph bidirected) (SinkKernels.erase block.val sink)
  intro component district
  obtain ⟨q, order, current, fixes, oldDistrict⟩ := block.property
  have erases : IntrinsicSinks.eraseAll block.val [sink] = SinkKernels.erase block.val sink := by
    funext x
    simp only [IntrinsicSinks.eraseAll, SinkKernels.erase, List.mem_singleton]
  refine ⟨q, IntrinsicSinks.intrinsic_after_district_sinks_of_finite (sinks := [sink]) fixes oldDistrict graph.rank
    (by intro _ _ edge; exact graph.parentBefore edge) entries all (by simp) ?_ ?_⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨isSink.contains, isSink.noChild⟩
  · rwa [erases]

private theorem experiment_parts_supported (entries : List Var) (all : ∀ x, x ∈ entries)
    (q : Experiment) :
    ∃ blocks : List (SuppliedBlock graph bidirected experimentNodes),
      (∀ b ∈ blocks, District (ambient graph bidirected) (fun x => x ∈ experimentNodes q) b.val) ∧
      unionOf (blocks.map Subtype.val) = (fun x => x ∈ experimentNodes q) ∧
      (blocks.map Subtype.val).Pairwise (Nonadjacent bidirected) :=
  districts_supported entries all (ambient graph bidirected) (fun x => x ∈ experimentNodes q) _
    (fun _ district => ⟨q, [], _, .nil, district⟩)

private theorem exists_block_system (entries : List Var) (all : ∀ x, x ∈ entries) :
    ∃ system : BlockSystem (SuppliedBlock graph bidirected experimentNodes) graph bidirected,
      (∀ b, system.members b = b.val) ∧
      (∀ b x, x ∈ system.sinks b ↔ SinkKernels.IsSink graph b.val x) := by
  classical
  let sinkData (b : SuppliedBlock graph bidirected experimentNodes) :=
    FiniteLists.ranked_selection entries all (SinkKernels.IsSink graph b.val) graph.rank
  let sinks (b : SuppliedBlock graph bidirected experimentNodes) := Classical.choose (sinkData b)
  have sinkDistinct (b : SuppliedBlock graph bidirected experimentNodes) : (sinks b).Nodup :=
    (Classical.choose_spec (sinkData b)).1
  have sinkMembers (b : SuppliedBlock graph bidirected experimentNodes) (x : Var) :
      x ∈ sinks b ↔ SinkKernels.IsSink graph b.val x :=
    (Classical.choose_spec (sinkData b)).2.2 x
  let partData b x (hx : x ∈ sinks b) :=
    sink_parts_supported experimentNodes entries all b x ((sinkMembers b x).mp hx)
  let parts b x := if hx : x ∈ sinks b then Classical.choose (partData b x hx) else []
  have partsSpec (b : SuppliedBlock graph bidirected experimentNodes) (x : Var) (hx : x ∈ sinks b) :
      (∀ p ∈ parts b x, District (ambient graph bidirected) (SinkKernels.erase b.val x) p.val) ∧
      unionOf ((parts b x).map Subtype.val) = SinkKernels.erase b.val x ∧
      ((parts b x).map Subtype.val).Pairwise (Nonadjacent bidirected) := by
    simpa only [parts, dite_eq_left hx] using Classical.choose_spec (partData b x hx)
  let system : BlockSystem (SuppliedBlock graph bidirected experimentNodes) graph bidirected :=
    { members := Subtype.val
      rank := fun b => cardinalityOn entries b.val
      sinks := sinks
      sinkNodup := sinkDistinct
      sinkValid := fun b x => (sinkMembers b x).mp
      parts := parts
      partsCover := fun b x hx => (partsSpec b x hx).2.1
      partsSeparated := fun b x hx => (partsSpec b x hx).2.2
      partsSmaller := fun b x hx p hp =>
        cardinalityOn_decreases entries
          (fun v hv => (district_subset ((partsSpec b x hx).1 p hp) v hv).1)
          (all x) ((sinkMembers b x).mp hx).contains
          (fun atSink => (district_subset ((partsSpec b x hx).1 p hp) x atSink).2 rfl) }
  exact ⟨system, fun _ => rfl, sinkMembers⟩

universe v w z
variable {Value : Var → Type v} {First : Type w} {Second : Type z} {Weight : Type}

theorem intrinsic_kernel_eq_of_supplied_eq [Field Weight] [LE Weight] [LT Weight]
    [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight] [OrderedAdd Weight] (variables : Enumerated Var)
    (reference : ReferenceValues Value)
    (first : LocalModel Value First graph) (second : LocalModel Value Second graph)
    (firstLaw : FiniteLaw First Weight) (secondLaw : FiniteLaw Second Weight)
    (firstCompatible : ∀ left right, Nonadjacent bidirected left right →
      Independent (mass firstLaw) (first.stateBlock left) (first.stateBlock right))
    (secondCompatible : ∀ left right, Nonadjacent bidirected left right →
      Independent (mass secondLaw) (second.stateBlock left) (second.stateBlock right))
    (firstPositive : ∀ row, observedMass first.toModel firstLaw row > 0)
    (secondPositive : ∀ row, observedMass second.toModel secondLaw row > 0)
    (sourcesAgree : ∀ q row, kernelMass first.toModel firstLaw (fun x => x ∈ experimentNodes q) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ experimentNodes q) row)
    {block : Var → Prop} (intrinsic : IsSuppliedIntrinsic graph bidirected experimentNodes block)
    (row : Valuation Value) :
    kernelMass first.toModel firstLaw block row = kernelMass second.toModel secondLaw block row := by
  obtain ⟨q, hIntrinsic⟩ := intrinsic
  obtain ⟨nodes, members, path⟩ := intrinsic_has_recovery_path variables hIntrinsic
  rw [← members]
  exact kernel_agreement_along_path first second firstLaw secondLaw firstCompatible secondCompatible
    firstPositive secondPositive (fun x => reference.reference x :: reference.other x)
    (fun x => List.nodup_cons.mpr ⟨reference.excludesReference x, reference.distinct x⟩)
    (fun x a => by
      by_cases h : a = reference.reference x
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (reference.includesAllOthers x a h))
    path (sourcesAgree q) row

/-- Exact source-coordinate equivalence for positive finite weighted SCMs.
Both directions use the intrinsic sets of the supplied experiment graphs.
No district partition or recovery path is a premise of this theorem. -/
theorem supplied_kernels_eq_iff_intrinsic_cells [Field Weight] [LE Weight] [LT Weight]
    [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight] [OrderedAdd Weight] (variables : Enumerated Var)
    (reference : ReferenceValues Value)
    (first : LocalModel Value First graph) (second : LocalModel Value Second graph)
    (firstLaw : FiniteLaw First Weight) (secondLaw : FiniteLaw Second Weight)
    (firstCompatible : ∀ left right, Nonadjacent bidirected left right →
      Independent (mass firstLaw) (first.stateBlock left) (first.stateBlock right))
    (secondCompatible : ∀ left right, Nonadjacent bidirected left right →
      Independent (mass secondLaw) (second.stateBlock left) (second.stateBlock right))
    (firstPositive : ∀ row, observedMass first.toModel firstLaw row > 0)
    (secondPositive : ∀ row, observedMass second.toModel secondLaw row > 0) :
    (∀ q row, kernelMass first.toModel firstLaw (fun x => x ∈ experimentNodes q) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ experimentNodes q) row) ↔
    (∀ block, IsSuppliedIntrinsic graph bidirected experimentNodes block → ∀ row,
      (∀ sink, SinkKernels.IsSink graph block sink → row sink ≠ reference.reference sink) →
      kernelMass first.toModel firstLaw block row = kernelMass second.toModel secondLaw block row) := by
  classical
  obtain ⟨entries, all⟩ := variables
  obtain ⟨system, members, sinks⟩ := exists_block_system (graph := graph) (bidirected := bidirected)
    experimentNodes entries all
  let partData (q : Experiment) :=
    experiment_parts_supported (graph := graph) (bidirected := bidirected) experimentNodes entries all q
  let parts (q : Experiment) := Classical.choose (partData q)
  have blocks (q : Experiment) : (parts q).map system.members = (parts q).map Subtype.val :=
    List.map_congr_left (fun block _ => members block)
  have cover (q : Experiment) :
      unionOf ((parts q).map system.members) = (fun x => x ∈ experimentNodes q) := by
    rw [blocks]
    exact (Classical.choose_spec (partData q)).2.1
  have separated (q : Experiment) : ((parts q).map system.members).Pairwise (Nonadjacent bidirected) := by
    rw [blocks]
    exact (Classical.choose_spec (partData q)).2.2
  have reachable (block : SuppliedBlock graph bidirected experimentNodes) :
      ∃ q nodes, (fun x => x ∈ nodes) = system.members block ∧
        KernelPath graph bidirected (experimentNodes q) nodes := by
    obtain ⟨q, intrinsic⟩ := block.property
    obtain ⟨nodes, hMembers, path⟩ := intrinsic_has_recovery_path ⟨entries, all⟩ intrinsic
    exact ⟨q, nodes, hMembers.trans (members block).symm, path⟩
  have agreement := supplied_kernels_eq_iff_corner_eq first second firstLaw secondLaw firstCompatible
    secondCompatible firstPositive secondPositive system reference experimentNodes parts cover separated reachable
  refine agreement.trans ?_
  constructor
  · intro h block intrinsic row nonreference
    have exactCell := h ⟨block, intrinsic⟩ row
      (fun sink hs => nonreference sink ((sinks ⟨block, intrinsic⟩ sink).mp hs))
    rwa [members] at exactCell
  · intro h block row nonreference
    rw [members]
    exact h block.val block.property row (fun sink hs => nonreference sink ((sinks block sink).mpr hs))

end ActualSources

#print axioms districts_exist
#print axioms supplied_kernels_eq_iff_intrinsic_cells

end CtfLean.IntrinsicSource
