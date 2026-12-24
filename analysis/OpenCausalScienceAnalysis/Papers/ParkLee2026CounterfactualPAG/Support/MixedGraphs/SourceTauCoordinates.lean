import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceTauRealization

/-! The supplied intrinsic cells are exactly the available coordinates
of the actual tau array. Full rows are reduced to their sink and tail entries. -/

namespace CtfLean.SourceTauCoordinates

open WorldTerms FiniteExogenous KernelSemantics CompleteMomentLabels
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open ControlledCumulantMap EvidenceTauRealization

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : WorldTerms.Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {bidirected : V → V → Prop} {Experiment : Type}
variable {experimentNodes : Experiment → List V} {reference : ReferenceValues Value}

private noncomputable def finiteBlock (retained : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter retained

omit [DecidableEq V] in
private theorem mem_finiteBlock {retained : V → Prop} {v : V} :
    v ∈ finiteBlock retained ↔ retained v := by
  classical
  simp [finiteBlock]

private theorem intrinsic_block_connected {retained : V → Prop}
    (intrinsic : IsSuppliedIntrinsic graph bidirected experimentNodes retained) :
    Connected bidirected (finiteBlock retained) := by
  obtain ⟨_, _, random, _, root, rootRandom, district⟩ := intrinsic
  have rootRetained := (district root).mpr ⟨rootRandom, Walk.refl root⟩
  refine ⟨⟨root, mem_finiteBlock.mpr rootRetained⟩, ?_⟩
  intro x y hx hy
  have xWalk := ((district x).mp (mem_finiteBlock.mp hx)).2
  have yWalk := ((district y).mp (mem_finiteBlock.mp hy)).2
  have walk := (xWalk.reverse (by intro a b edge; exact ⟨edge.2.1, edge.1, edge.2.2.symm⟩)).trans yWalk
  have follows (z : V) (steps : Walk (biEdge (ambient graph bidirected) random) x z) :
      retained z ∧ PathIn bidirected (finiteBlock retained) x z := by
    induction steps with
    | refl => exact ⟨mem_finiteBlock.mp hx, .stay⟩
    | @tail p q beforePath edge ih =>
      have qRetained := (district q).mpr ⟨edge.2.1, (xWalk.trans beforePath).tail edge⟩
      refine ⟨qRetained, ?_⟩
      by_cases same : p = q
      · exact same ▸ ih.2
      · rcases edge.2.2 with forward | backward
        · exact .forward ⟨(p, q), mem_finiteBlock.mpr ih.1, mem_finiteBlock.mpr qRetained, same, forward⟩ ih.2
        · exact .backward ⟨(q, p), mem_finiteBlock.mpr qRetained, mem_finiteBlock.mpr ih.1, Ne.symm same, backward⟩ ih.2
  exact (follows y walk).2

local notation "Cell" => RealWeights.IntrinsicCell graph bidirected experimentNodes reference
local notation "KeyAt" => ControlledTau.Key (admissible := Connected bidirected) (graph := graph) reference.reference

noncomputable def cellKey (cell : Cell) : KeyAt :=
  let B : Block (Connected bidirected) := ⟨finiteBlock cell.retained, intrinsic_block_connected cell.intrinsic⟩
  ⟨B, (fun v => ⟨cell.row v.val, cell.nonreference v.val
      ⟨mem_finiteBlock.mp v.property.1, fun x hx edge => v.property.2 ⟨x, mem_finiteBlock.mpr hx, edge⟩⟩⟩,
    fun v => cell.row v.val)⟩

omit [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
theorem mem_cellKey (cell : Cell) (v : V) : v ∈ (cellKey cell).1.val ↔ cell.retained v :=
  mem_finiteBlock

omit [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
theorem intrinsic_cell_eq_tau (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
    (cell : Cell) :
    RealWeights.intrinsicCells m cell =
      actualTau bidirected reference.reference m (cellKey cell) := by
  classical
  let i := cellKey cell
  let alternative := cornerValuation reference.reference i.1.val i.2
  have sameRetained : cell.retained = fun v => v ∈ i.1.val :=
    funext fun v => propext (mem_cellKey cell v).symm
  change kernelMass m.mechanism.toModel m.law cell.retained cell.row =
    kernelMass m.mechanism.toModel m.law (fun v => v ∈ i.1.val) alternative
  rw [← sameRetained]
  apply kernelMass_eq_of_equal_retained_and_external_rows
  · intro v hv
    by_cases parent : Tail graph i.1.val v
    · exact (cornerValuation_tail reference.reference i.1.val i.2 ⟨v, parent⟩).symm
    · have sink : Sink graph i.1.val v := ⟨(mem_cellKey cell v).mpr hv, parent⟩
      exact (cornerValuation_sink reference.reference i.1.val i.2 ⟨v, sink⟩).symm
  · rintro v _ ⟨child, belongs, edge⟩
    have parent : Tail graph i.1.val v := ⟨child, (mem_cellKey cell child).mpr belongs, edge⟩
    exact (cornerValuation_tail reference.reference i.1.val i.2 ⟨v, parent⟩).symm

omit [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
theorem supplied_eq_iff_available_tau_eq (vertices : Enumerated V)
    (first second : RealWeights.PositiveModel.{0, 0} Value graph bidirected) :
    RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ↔
      ∀ cell : Cell,
        actualTau bidirected reference.reference first (cellKey cell) =
          actualTau bidirected reference.reference second (cellKey cell) := by
  rw [RealWeights.supplied_eq_iff_intrinsic_cells_eq vertices experimentNodes reference]
  constructor
  · intro same cell
    rw [← intrinsic_cell_eq_tau, ← intrinsic_cell_eq_tau]
    exact congrFun same cell
  · intro same
    funext cell
    rw [intrinsic_cell_eq_tau, intrinsic_cell_eq_tau]
    exact same cell

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem corners_heq_of_same_row {left right : Block (Connected bidirected)} (same : left = right)
    (a : Corner (graph := graph) reference.reference left.val)
    (b : Corner (graph := graph) reference.reference right.val) (row : Valuation Value)
    (aSink : ∀ v, (a.1 v).val = row v.val) (aTail : ∀ v, a.2 v = row v.val)
    (bSink : ∀ v, (b.1 v).val = row v.val) (bTail : ∀ v, b.2 v = row v.val) :
    HEq a b := by
  subst right
  apply heq_of_eq
  apply Prod.ext
  · funext v
    exact Subtype.ext ((aSink v).trans (bSink v).symm)
  · funext v
    exact (aTail v).trans (bTail v).symm

omit [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
theorem available_tau_keys_iff (i : KeyAt) :
    (∃ cell : Cell, cellKey cell = i) ↔
      IsSuppliedIntrinsic graph bidirected experimentNodes (fun v => v ∈ i.1.val) := by
  constructor
  · rintro ⟨cell, rfl⟩
    have same : cell.retained = (fun v => v ∈ (cellKey cell).1.val) :=
      funext fun v => propext (mem_cellKey cell v).symm
    rw [← same]
    exact cell.intrinsic
  · intro intrinsic
    let row := cornerValuation reference.reference i.1.val i.2
    have sinkRow (v : Subtype (ControlledCumulantMap.Sink graph i.1.val)) :
        row v.val = (i.2.1 v).val := cornerValuation_sink reference.reference i.1.val i.2 v
    have tailRow (v : Subtype (Tail graph i.1.val)) :
        row v.val = i.2.2 v := cornerValuation_tail reference.reference i.1.val i.2 v
    have nonreference (v : V)
        (sink : SinkKernels.IsSink graph (fun v => v ∈ i.1.val) v) : row v ≠ reference.reference v := by
      let site : Subtype (ControlledCumulantMap.Sink graph i.1.val) :=
        ⟨v, sink.contains, fun ⟨child, inside, edge⟩ => sink.noChild child inside edge⟩
      rw [show row v = (i.2.1 site).val from sinkRow site]
      exact (i.2.1 site).property
    let cell : Cell := ⟨fun v => v ∈ i.1.val, intrinsic, row, nonreference⟩
    have equalBlock : (cellKey cell).1 = i.1 := Subtype.ext (Finset.ext (mem_cellKey cell))
    refine ⟨cell, Sigma.ext equalBlock ?_⟩
    exact corners_heq_of_same_row equalBlock (cellKey cell).2 i.2 row
      (fun _ => rfl) (fun _ => rfl) (fun v => (sinkRow v).symm) (fun v => (tailRow v).symm)

#print axioms available_tau_keys_iff
#print axioms mem_cellKey
#print axioms intrinsic_cell_eq_tau
#print axioms supplied_eq_iff_available_tau_eq

end CtfLean.SourceTauCoordinates
