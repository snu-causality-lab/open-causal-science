import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalWitnessWeights
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceOpenRealization
import Mathlib.Topology.Instances.Rat

/-! The small-coefficient box over `ℚ` yields actual Evidence SCMs
whose finite independent edge and private roots have rational weights. -/

namespace CtfLean.RationalWitnessWeights

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open FiniteProductLaw CliqueRootRecording EvidenceRootModel EvidenceOpenRealization
open EdgeSignMoments BlockSelectionExpansion LocalResponseTables BlockCoefficientBox
open scoped BigOperators

variable {V Label : Type} [Fintype V] [DecidableEq V] [Fintype Label] [DecidableEq Label]
variable {Value Basis : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {n : Nat}

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (ResponseTable Value graph v)] in
theorem evidenceRootWeight_isRational (edges : Edges V n) (conditional : Conditional edges Value graph)
    (rational : ∀ v config a, IsRational (conditional v config a)) :
    ∀ root a, IsRational (rootWeight edges conditional root a) := by
  intro root a
  cases root with
  | inl _ => exact isRational_one.div (isRational_nat 2)
  | inr v =>
    unfold rootWeight privateMass
    exact finset_prod_isRational _ _ (fun config _ => rational v config (a config))

private def rationalSign (edges : Edges V n) (edgeLabel : Fin n → Label) (v : V)
    (config : LocalSigns edges v) (key : Label) : ℚ :=
  chosenSign edges edgeLabel v key (extendConfig edges v config)

omit [Fintype V] [Fintype Label] in
private theorem rationalSign_bounded (edges : Edges V n) (edgeLabel : Fin n → Label) (v : V)
    (config : LocalSigns edges v) (key : Label) :
    |rationalSign edges edgeLabel v config key| ≤ 1 := by
  unfold rationalSign chosenSign
  rcases vertex_sign_values edges v _ with negative | positive
  · rw [negative]
    norm_num
  · rw [positive]
    norm_num

omit [Fintype V] [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem cast_rational_table (edges : Edges V n) (edgeLabel : Fin n → Label)
    (reference : (v : V) → ResponseTable Value graph v → ℚ)
    (index : (v : V) → Label → Basis v)
    (dual : (v : V) → Basis v → ResponseTable Value graph v → ℚ)
    (coefficient : V → Label → ℚ) (v : V) (config : LocalSigns edges v) (a : ResponseTable Value graph v) :
    ((table (reference v) (index v) (dual v) (coefficient v)
        (rationalSign edges edgeLabel v config) a : ℚ) : ℝ) =
      perturbedTables edges edgeLabel (fun v r => (reference v r : ℝ)) index
        (fun v b r => (dual v b r : ℝ)) (fun v key => (coefficient v key : ℝ)) v config a := by
  change Rat.castHom ℝ (table (reference v) (index v) (dual v) (coefficient v)
      (rationalSign edges edgeLabel v config) a) = _
  simp only [table, adjustment, map_mul, map_add, map_one, map_sum]
  rfl

/-- Every nearby prescribed rational block parameter vector admits the
same actual positive lookup construction using rational finite weights. -/
theorem open_box_of_rational_evidence_scms (edges : Edges V n) (edgeLabel : Fin n → Label)
    (bidirected : V → V → Prop)
    (fwd : ∀ e, bidirected (edges e).1 (edges e).2)
    (bwd : ∀ e, bidirected (edges e).2 (edges e).1)
    (block : Label → Finset V) (pivot : Label → V) (pivot_in_block : ∀ key, pivot key ∈ block key)
    (reference : (v : V) → ResponseTable Value graph v → ℚ) (index : ∀ v, Label → Basis v)
    (dual : ∀ v, Basis v → ResponseTable Value graph v → ℚ)
    (reference_positive : ∀ v r, 0 < reference v r)
    (reference_total : ∀ v, ∑ r, reference v r = 1)
    (dual_centered : ∀ v basis, expectation (reference v) (dual v basis) = 0) :
    ∃ box : Set (Label → ℚ), IsOpen box ∧ (0 : Label → ℚ) ∈ box ∧
      ∀ target ∈ box, ∃ coefficient : V → Label → ℚ,
        (∀ v key, v ∉ block key → coefficient v key = 0) ∧
        (∀ key, (∏ v ∈ block key, coefficient v key) = target key) ∧
        let p := perturbedTables edges edgeLabel (fun v r => (reference v r : ℝ)) index
          (fun v b r => (dual v b r : ℝ)) (fun v key => (coefficient v key : ℝ))
        ∃ (normalized : ∀ v config, ∑ r, p v config r = 1)
          (positive : ∀ v config r, 0 < p v config r),
          let m := positiveModel edges bidirected fwd bwd p normalized positive
          (∃ roots : Presentation m, ∀ r a, IsRational (roots.weight r a)) ∧
          RationalRows m.law ∧
          ∀ tables : ResponseState Value graph,
            0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables) := by
  obtain ⟨box, openBox, zeroIn, realize⟩ := open_box_with_positive_tables
    block pivot pivot_in_block reference index dual reference_positive reference_total dual_centered
  refine ⟨box, openBox, zeroIn, ?_⟩
  intro target inside
  obtain ⟨coefficient, zeroOutside, products, normalizedRat, positiveRat⟩ := realize target inside
  let p := perturbedTables edges edgeLabel (fun v r => (reference v r : ℝ)) index
    (fun v b r => (dual v b r : ℝ)) (fun v key => (coefficient v key : ℝ))
  let q (v : V) (config : LocalSigns edges v) (a : ResponseTable Value graph v) :=
    table (reference v) (index v) (dual v) (coefficient v) (rationalSign edges edgeLabel v config) a
  have cast (v : V) (config : LocalSigns edges v) (a : ResponseTable Value graph v) :
      (q v config a : ℝ) = p v config a :=
    cast_rational_table edges edgeLabel reference index dual coefficient v config a
  have normalized (v : V) (config : LocalSigns edges v) : ∑ r, p v config r = 1 := by
    simp only [← cast]
    change (∑ r, Rat.castHom ℝ (q v config r)) = _
    rw [← map_sum, normalizedRat v (rationalSign edges edgeLabel v config), map_one]
  have positive (v : V) (config : LocalSigns edges v) (r : ResponseTable Value graph v) :
      0 < p v config r := by
    rw [← cast]
    exact_mod_cast positiveRat v (rationalSign edges edgeLabel v config)
      (rationalSign_bounded edges edgeLabel v config) r
  have rational (v : V) (config : LocalSigns edges v) (r : ResponseTable Value graph v) :
      IsRational (p v config r) := ⟨q v config r, cast v config r⟩
  refine ⟨coefficient, zeroOutside, products, normalized, positive, ?_, ?_, ?_⟩
  · exact ⟨evidencePresentation edges fwd bwd p normalized positive, evidenceRootWeight_isRational edges p rational⟩
  · exact productLaw_rationalRows _ (evidenceRootWeight_isRational edges p rational)
      (fun root a => (rootWeight_positive edges p positive root a).le)
      (rootWeight_normalized edges p normalized)
  · exact every_table_positive edges p normalized positive

#print axioms open_box_of_rational_evidence_scms

end CtfLean.RationalWitnessWeights
