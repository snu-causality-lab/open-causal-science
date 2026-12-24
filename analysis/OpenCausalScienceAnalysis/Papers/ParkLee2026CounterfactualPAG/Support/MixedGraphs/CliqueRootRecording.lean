import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceRootModel
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ParentRecordingContrast
import Mathlib.Data.Fintype.Pi

/-! Independent primitive roots for the Evidence models and their
parent-recording extensions. -/

namespace CtfLean.CliqueRootRecording

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open FiniteProductLaw ParentRecording TermRatioSemantics
open scoped BigOperators

variable {V : Type} {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}

abbrev PositiveModel (Value : V → Type) (graph : Graph V) (bidirected : V → V → Prop) :=
  RealWeights.PositiveModel.{0,0} Value graph bidirected

noncomputable def rootMass {R : Type} {D : R → Type}
    (finiteRoot : Fintype R) (decidableRoot : DecidableEq R) (finiteValue : ∀ r, Fintype (D r))
    (weight : (r : R) → D r → ℝ) (event : ((r : R) → D r) → Prop) : ℝ :=
  letI := finiteRoot
  letI := decidableRoot
  letI := finiteValue
  finiteMass (productWeight weight) event

/-- An exact realization of the SCM by independent finite roots. Each
structural response reads only roots whose scope contains its vertex. -/
structure Presentation (model : PositiveModel Value graph bidirected) where
  Root : Type
  RootValue : Root → Type
  rootFinite : Fintype Root
  rootDecidableEq : DecidableEq Root
  rootValueFinite : ∀ r, Fintype (RootValue r)
  scope : Root → V → Prop
  clique : ∀ r x y, x ≠ y → scope r x → scope r y → bidirected x y
  weight : (r : Root) → RootValue r → ℝ
  nonnegative : ∀ r a, 0 ≤ weight r a
  normalized : letI := rootValueFinite; ∀ r, ∑ a, weight r a = 1
  encode : ((r : Root) → RootValue r) ≃ model.State
  localResponse : (x : V) →
    ((r : Subtype (fun r => scope r x)) → RootValue r.val) → ResponseTable Value graph x
  reads : ∀ state x,
    responseState model.mechanism.toModel (encode state) x =
      localResponse x (fun r => state r.val)
  mass_eq : ∀ event : model.State → Prop, mass model.law event =
    rootMass rootFinite rootDecidableEq rootValueFinite weight (event ∘ encode)

section Evidence

open EvidenceRootModel EdgeSignMoments

variable [Fintype V] [DecidableEq V] [∀ x, Fintype (ResponseTable Value graph x)]
variable {n : Nat}

omit [Fintype V] [DecidableEq V] in
private theorem evidence_clique (edges : Edges V n)
    (fwd : ∀ e, bidirected (edges e).1 (edges e).2)
    (bwd : ∀ e, bidirected (edges e).2 (edges e).1) :
    ∀ r x y, x ≠ y → scope edges r x → scope edges r y → bidirected x y := by
  intro root x y different atX atY
  cases root with
  | inr owner => exact (different (atX.symm.trans atY)).elim
  | inl edge =>
    rcases atX with leftX | rightX <;> rcases atY with leftY | rightY
    · exact (different (leftX.trans leftY.symm)).elim
    · simpa only [leftX, rightY] using fwd edge
    · simpa only [rightX, leftY] using bwd edge
    · exact (different (rightX.trans rightY.symm)).elim

/-- The actual positive Evidence open-realization model has one
two-endpoint root per chosen edge and one private root per vertex. -/
noncomputable def evidencePresentation (edges : Edges V n)
    (fwd : ∀ e, bidirected (edges e).1 (edges e).2)
    (bwd : ∀ e, bidirected (edges e).2 (edges e).1)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    Presentation (positiveModel edges bidirected fwd bwd conditional normalized positive) where
  Root := Fin n ⊕ V
  RootValue := RootValue edges Value graph
  rootFinite := inferInstance
  rootDecidableEq := inferInstance
  rootValueFinite := rootValueFintype edges
  scope := scope edges
  clique := evidence_clique edges fwd bwd
  weight := rootWeight edges conditional
  nonnegative r a := (rootWeight_positive edges conditional positive r a).le
  normalized := rootWeight_normalized edges conditional normalized
  encode := Equiv.refl _
  localResponse := mechanism edges
  reads _ _ := rfl
  mass_eq event := congrFun (law_mass edges conditional normalized positive) event

end Evidence

section Reset

variable [Fintype V] [DecidableEq V] {Recorded : V → Type}
variable {model : PositiveModel Value graph bidirected}
variable [∀ x, Fintype (ParentValues Recorded graph x)]
variable (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)

namespace Presentation

abbrev ResetRootValue (roots : Presentation model) : roots.Root ⊕ V → Type
  | .inl r => roots.RootValue r
  | .inr x => Option (ParentValues Recorded graph x)

def resetScope (roots : Presentation model) : roots.Root ⊕ V → V → Prop
  | .inl r, x => roots.scope r x
  | .inr owner, x => owner = x

noncomputable def resetRootWeight (roots : Presentation model) (epsilon : ℝ) :
    (r : roots.Root ⊕ V) → ResetRootValue (Recorded := Recorded) roots r → ℝ
  | .inl r => roots.weight r
  | .inr x => resetWeight epsilon x

def encodeReset (roots : Presentation model) :
    ((r : roots.Root ⊕ V) → ResetRootValue (Recorded := Recorded) roots r) ≃
      model.State × ResetNoise Recorded graph :=
  (Equiv.sumPiEquivProdPi _).trans (Equiv.prodCongr roots.encode (Equiv.refl _))

@[instance_reducible]
noncomputable def finiteResetRootValue (roots : Presentation model)
    (r : roots.Root ⊕ V) : Fintype (ResetRootValue (Recorded := Recorded) roots r) :=
  match r with
  | .inl root => roots.rootValueFinite root
  | .inr x => inferInstanceAs (Fintype (Option (ParentValues Recorded graph x)))

def localResetResponse (roots : Presentation model) (x : V)
    (localState : (r : Subtype (fun r => roots.resetScope r x)) → roots.ResetRootValue (Recorded := Recorded) r.val) :
    ResponseTable Recorded graph x :=
  fun parents =>
    recordValue shape x
      (roots.localResponse x (fun r => localState ⟨.inl r.val, r.property⟩)
        (fun p edge => project shape p (parents p edge)))
      ((localState ⟨.inr x, rfl⟩).getD parents)

@[instance_reducible]
def finiteResetRoot (roots : Presentation model) : Fintype (roots.Root ⊕ V) :=
  letI := roots.rootFinite
  inferInstance

@[instance_reducible]
def decidableResetRoot (roots : Presentation model) : DecidableEq (roots.Root ⊕ V) :=
  letI := roots.rootDecidableEq
  inferInstance

private theorem mass_eq_reset (roots : Presentation model) (reference : Valuation Recorded)
    (epsilon : ℝ) (low : 0 < epsilon) (high : epsilon ≤ 1)
    (event : model.State × ResetNoise Recorded graph → Prop) :
    mass (RelabelProductLaw.product model.law (resetLaw reference epsilon low.le high)) event =
      rootMass roots.finiteResetRoot roots.decidableResetRoot roots.finiteResetRootValue
        (roots.resetRootWeight (Recorded := Recorded) epsilon) (event ∘ roots.encodeReset) := by
  classical
  let _ := roots.rootFinite
  let _ := roots.rootDecidableEq
  let _ := roots.rootValueFinite
  let _ : ∀ r, Fintype (roots.ResetRootValue (Recorded := Recorded) r) := roots.finiteResetRootValue
  rw [mass_product_resetLaw]
  unfold resetMixMass
  simp only [roots.mass_eq, rootMass]
  symm
  calc
    _ = ∑ pair : (((r : roots.Root) → roots.RootValue r) × ResetNoise Recorded graph),
        if event (roots.encode pair.1, pair.2) then
          productWeight roots.weight pair.1 * productWeight (resetWeight epsilon) pair.2 else 0 := by
      unfold finiteMass
      let split := Equiv.sumPiEquivProdPi (roots.ResetRootValue (Recorded := Recorded))
      apply Finset.sum_equiv split (fun _ => by simp)
      intro state _
      change (if event (roots.encode (fun r => state (.inl r)), fun x => state (.inr x)) then
          productWeight (roots.resetRootWeight (Recorded := Recorded) epsilon) state else 0) = _
      rw [show productWeight (roots.resetRootWeight (Recorded := Recorded) epsilon) state =
          productWeight roots.weight (fun r => state (.inl r)) *
            productWeight (resetWeight epsilon) (fun x => state (.inr x)) by
        unfold productWeight
        rw [Fintype.prod_sum_type]
        rfl]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro noise _
      unfold finiteMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro state _
      by_cases hit : event (roots.encode state, noise) <;> simp [hit]

/-- The actual positive reset model keeps all original scopes and adds
one independent private reset root at each vertex. -/
noncomputable def withReset (roots : Presentation model)
    (reference : Valuation Recorded) (epsilon : ℝ) (low : 0 < epsilon) (high : epsilon ≤ 1) :
    Presentation (resetPositiveModel shape reference epsilon low high model) where
  Root := roots.Root ⊕ V
  RootValue := roots.ResetRootValue
  rootFinite := roots.finiteResetRoot
  rootDecidableEq := roots.decidableResetRoot
  rootValueFinite := roots.finiteResetRootValue
  scope := roots.resetScope
  clique r x y different atX atY := by
    cases r with
    | inl root => exact roots.clique root x y different atX atY
    | inr owner => exact (different (atX.symm.trans atY)).elim
  weight := roots.resetRootWeight epsilon
  nonnegative r a := by
    cases r with
    | inl root => exact roots.nonnegative root a
    | inr x => exact resetWeight_nonnegative epsilon (le_of_lt low) high x a
  normalized r := by
    cases r with
    | inl root => exact roots.normalized root
    | inr x => exact resetWeight_normalized reference epsilon x
  encode := roots.encodeReset
  localResponse := localResetResponse shape roots
  reads state x := by
    funext parents
    change recordValue shape x
        (responseState model.mechanism.toModel (roots.encode (fun r => state (.inl r))) x
          (fun p edge => project shape p (parents p edge)))
        ((state (.inr x)).getD parents) = _
    rw [roots.reads]
    rfl
  mass_eq event := roots.mass_eq_reset reference epsilon low high event

end Presentation

/-- A contrast after deterministic recording gives an actual positive,
same-supplied-data counterpair with independent clique-scoped roots. -/
theorem recorded_response_counterpair_with_clique_roots {Experiment : Type}
    (nodes : Experiment → List V) (reference : Valuation Recorded)
    (left right : PositiveModel Value graph bidirected)
    (leftRoots : Presentation left) (rightRoots : Presentation right)
    (event : ResponseState Recorded graph → Prop)
    (agreement : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (different : mass left.law (fun state => event
        (responseState (recordedModel shape left.mechanism.toModel) state)) ≠
      mass right.law (fun state => event
        (responseState (recordedModel shape right.mechanism.toModel) state))) :
    ∃ first second : PositiveModel Recorded graph bidirected,
      Nonempty (Presentation first) ∧ Nonempty (Presentation second) ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      mass first.law (fun state => event (responseState first.mechanism.toModel state)) ≠
        mass second.law (fun state => event (responseState second.mechanism.toModel state)) := by
  let firstEvent (state : left.State × ResetNoise Recorded graph) :=
    event (responseState (resetModel shape left.mechanism.toModel) state)
  let secondEvent (state : right.State × ResetNoise Recorded graph) :=
    event (responseState (resetModel shape right.mechanism.toModel) state)
  have initialContrast : mass left.law (fun state => firstEvent (state, fun _ => none)) ≠
      mass right.law (fun state => secondEvent (state, fun _ => none)) := by
    simpa only [firstEvent, secondEvent, noReset_responseState] using different
  obtain ⟨epsilon, low, high, contrast⟩ :=
    exists_positive_reset_rate_of_contrast reference left.law right.law firstEvent secondEvent initialContrast
  exact ⟨resetPositiveModel shape reference epsilon low high left,
    resetPositiveModel shape reference epsilon low high right,
    ⟨leftRoots.withReset shape reference epsilon low high⟩,
    ⟨rightRoots.withReset shape reference epsilon low high⟩,
    resetPositiveModels_supplied_agree shape nodes reference epsilon low high left right agreement, contrast⟩

end Reset

#print axioms evidencePresentation
#print axioms Presentation.withReset
#print axioms recorded_response_counterpair_with_clique_roots

end CtfLean.CliqueRootRecording
