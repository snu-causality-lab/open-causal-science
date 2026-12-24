import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceRootModel
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockCoefficientBox

/-! Positive SCM realizations for the local response-table perturbations. -/

namespace CtfLean.EvidenceOpenRealization

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open EvidenceRootModel EdgeSignMoments BlockSelectionExpansion LocalResponseTables
open scoped BigOperators

variable {Vertex Label : Type} [Fintype Vertex] [DecidableEq Vertex]
variable [Fintype Label] [DecidableEq Label] {n : Nat}
variable {Value Basis : Vertex → Type} {graph : Graph Vertex}
variable [∀ v, Fintype (ResponseTable Value graph v)]

/-- The sign at a vertex only uses bits on its incident edge roots. -/
def extendConfig (edges : Edges Vertex n) (v : Vertex) (localConfig : LocalSigns edges v) :
    Signs n := fun e => if h : v = (edges e).1 ∨ v = (edges e).2 then localConfig ⟨e, h⟩ else false

noncomputable def localSign (edges : Edges Vertex n) (edgeLabel : Fin n → Label) (v : Vertex)
    (config : LocalSigns edges v) (key : Label) : ℝ :=
  chosenSign edges edgeLabel v key (extendConfig edges v config)

omit [Fintype Vertex] [Fintype Label] [∀ v, Fintype (ResponseTable Value graph v)] in
theorem localSign_eq (edges : Edges Vertex n) (edgeLabel : Fin n → Label) (v : Vertex)
    (bits : Signs n) (key : Label) :
    localSign edges edgeLabel v (incidentConfig edges bits v) key =
      chosenSign edges edgeLabel v key bits := by
  unfold localSign chosenSign
  congr 1
  apply vertex_sign_depends_on_incident_edges
  intro e incident
  simp [extendConfig, incident, incidentConfig]

omit [Fintype Vertex] [Fintype Label] [∀ v, Fintype (ResponseTable Value graph v)] in
theorem localSign_bound (edges : Edges Vertex n) (edgeLabel : Fin n → Label) (v : Vertex)
    (config : LocalSigns edges v) (key : Label) :
    |localSign edges edgeLabel v config key| ≤ 1 := by
  unfold localSign chosenSign
  rcases vertex_sign_values edges v _ with negative | positive
  · rw [negative]
    norm_num
  · rw [positive]
    norm_num

noncomputable def perturbedTables (edges : Edges Vertex n) (edgeLabel : Fin n → Label)
    (reference : ∀ v, ResponseTable Value graph v → ℝ) (index : ∀ v, Label → Basis v)
    (dual : ∀ v, Basis v → ResponseTable Value graph v → ℝ)
    (coefficient : Vertex → Label → ℝ) : Conditional edges Value graph :=
  fun v config => table (reference v) (index v) (dual v) (coefficient v)
    (localSign edges edgeLabel v config)

theorem open_box_of_positive_scms
    (edges : Edges Vertex n) (edgeLabel : Fin n → Label)
    (bidirected : Vertex → Vertex → Prop)
    (fwd : ∀ e, bidirected (edges e).1 (edges e).2)
    (bwd : ∀ e, bidirected (edges e).2 (edges e).1)
    (block : Label → Finset Vertex) (pivot : Label → Vertex)
    (pivot_in_block : ∀ key, pivot key ∈ block key)
    (reference : ∀ v, ResponseTable Value graph v → ℝ)
    (index : ∀ v, Label → Basis v)
    (dual : ∀ v, Basis v → ResponseTable Value graph v → ℝ)
    (reference_positive : ∀ v r, 0 < reference v r)
    (reference_total : ∀ v, ∑ r, reference v r = 1)
    (dual_centered : ∀ v basis, expectation (reference v) (dual v basis) = 0) :
    ∃ box : Set (Label → ℝ), IsOpen box ∧ (0 : Label → ℝ) ∈ box ∧
      ∀ target ∈ box, ∃ coefficient : Vertex → Label → ℝ,
        (∀ v key, v ∉ block key → coefficient v key = 0) ∧
        (∀ key, (∏ v ∈ block key, coefficient v key) = target key) ∧
        let p := perturbedTables edges edgeLabel reference index dual coefficient
        ∃ (normalized : ∀ v config, ∑ r, p v config r = 1)
          (positive : ∀ v config r, 0 < p v config r),
          let m := positiveModel edges bidirected fwd bwd p normalized positive
          ∀ tables : ResponseState Value graph,
            0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables) := by
  obtain ⟨box, openBox, containsZero, realizes⟩ :=
    BlockCoefficientBox.open_box_with_positive_tables block pivot pivot_in_block
      reference index dual reference_positive reference_total dual_centered
  refine ⟨box, openBox, containsZero, ?_⟩
  intro target target_in
  obtain ⟨coefficient, zeroOutside, products, normalized, positive⟩ := realizes target target_in
  let p := perturbedTables edges edgeLabel reference index dual coefficient
  have p_normalized : ∀ v config, ∑ r, p v config r = 1 :=
    fun v config => normalized v (localSign edges edgeLabel v config)
  have p_positive : ∀ v config r, 0 < p v config r :=
    fun v config => positive v (localSign edges edgeLabel v config)
      (localSign_bound edges edgeLabel v config)
  exact ⟨coefficient, zeroOutside, products, p_normalized, p_positive,
    every_table_positive edges p p_normalized p_positive⟩

#print axioms localSign_eq
#print axioms open_box_of_positive_scms

end CtfLean.EvidenceOpenRealization
