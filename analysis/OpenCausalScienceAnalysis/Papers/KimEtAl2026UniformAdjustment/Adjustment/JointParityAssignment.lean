import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityProjected
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityProductSelection

/-! Independent actual treatment coordinates and parity seeds are allocated to original sites. -/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting
open scoped Classical BigOperators

variable {Full Root : Type} {vis : Full → Prop}
variable (Treat : Obs vis → Prop) (Level : Subtype Treat → Type)

abbrev ActualAt (x : Full) := {t : Subtype Treat // t.val.val = x}

abbrev AssignmentNoise (x : Full) :=
  Bool × ((t : ActualAt Treat x) → Level t.val)

def sampleState (action : (t : Subtype Treat) → Level t) (bits : Token vis Root → Bool) :
    CanonicalState vis (AssignmentNoise Treat Level) (fun _ : Root => Bool) :=
  (fun x => (bits (.inl x), fun t => action t.val), fun r => bits (.inr r))

def stateAction (state : CanonicalState vis (AssignmentNoise Treat Level) (fun _ : Root => Bool))
    (t : Subtype Treat) : Level t := (state.1 t.val).2 ⟨t, rfl⟩

def stateBits (state : CanonicalState vis (AssignmentNoise Treat Level) (fun _ : Root => Bool)) :
    Token vis Root → Bool :=
  Sum.elim (fun v => (state.1 v).1) state.2

def sampleStateEquiv :
    (((t : Subtype Treat) → Level t) × (Token vis Root → Bool)) ≃
      CanonicalState vis (AssignmentNoise Treat Level) (fun _ : Root => Bool) where
  toFun u := sampleState Treat Level u.1 u.2
  invFun u := (stateAction Treat Level u, stateBits Treat Level u)
  left_inv u := by
    apply Prod.ext
    · rfl
    · funext q
      cases q <;> rfl
  right_inv u := by
    apply Prod.ext
    · funext v
      apply Prod.ext
      · rfl
      · funext t
        obtain ⟨⟨s, assigned⟩, same⟩ := t
        have equal : s = v := Subtype.ext same
        subst s
        rfl
    · rfl

variable [Fintype (Obs vis)] [Fintype (Subtype Treat)] [Fintype Root]
variable [∀ x, Fintype (ActualAt Treat x)]

noncomputable def tokenWeight (prior : (t : Subtype Treat) → Level t → ℝ) :
    (q : Token vis Root) → Message vis (AssignmentNoise Treat Level) (fun _ : Root => Bool) q → ℝ
  | .inl v, x => (2 : ℝ)⁻¹ * ∏ t : ActualAt Treat v.val, prior t.val (x.2 t)
  | .inr _, _ => (2 : ℝ)⁻¹

def actualFiberEquiv (x : Obs vis) : ActualAt Treat x.val ≃ {t : Subtype Treat // t.val = x} where
  toFun t := ⟨t.val, Subtype.ext t.property⟩
  invFun t := ⟨t.val, congrArg Subtype.val t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sample_product (prior : (t : Subtype Treat) → Level t → ℝ)
    (action : (t : Subtype Treat) → Level t) (bits : Token vis Root → Bool) :
    (∏ q, tokenWeight Treat Level prior q (sourceNoise (sampleState Treat Level action bits) q)) =
      (∏ t, prior t (action t)) * ∏ _ : Token vis Root, (2 : ℝ)⁻¹ := by
  classical
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  change
    ((∏ v : Obs vis, (2 : ℝ)⁻¹ * ∏ t : ActualAt Treat v.val, prior t.val (action t.val)) *
      (∏ _ : Root, (2 : ℝ)⁻¹)) =
      (∏ t, prior t (action t)) * ((∏ _ : Obs vis, (2 : ℝ)⁻¹) * ∏ _ : Root, (2 : ℝ)⁻¹)
  rw [Finset.prod_mul_distrib]
  have h (v : Obs vis) :
      (∏ t : ActualAt Treat v.val, prior t.val (action t.val)) =
        ∏ t : {t : Subtype Treat // t.val = v}, prior t.val (action t.val) :=
    Fintype.prod_equiv (actualFiberEquiv Treat v) _ _ (fun _ => rfl)
  simp only [h]
  rw [Fintype.prod_fiberwise (fun t : Subtype Treat => t.val) (fun t => prior t (action t))]
  ring

variable {g : Graph Full}

omit [Fintype (Obs vis)] [Fintype (Subtype Treat)] [∀ x, Fintype (ActualAt Treat x)] in
theorem sample_parity_bits {r w y : Obs vis} {inside : List (Obs vis)}
    (certificate : ProjectedLayout g vis (AssignmentNoise Treat Level)
      (fun _ noise => noise.1) r w y inside)
    (action : (t : Subtype Treat) → Level t) (bits : Token vis (Fin certificate.forkCount) → Bool) :
    certificate.layout.bits (sampleState Treat Level action bits) = fun i => bits (certificate.slots i) := by
  funext i
  rw [certificate.bits_eq]
  cases certificate.slots i <;> rfl

variable [∀ t, Fintype (Level t)]

set_option maxHeartbeats 1000000 in
theorem canonical_selected_mass {r w y : Obs vis} {inside : List (Obs vis)}
    (certificate : ProjectedLayout g vis (AssignmentNoise Treat Level)
      (fun _ noise => noise.1) r w y inside)
    [Fintype (CanonicalState vis (AssignmentNoise Treat Level)
      (fun _ : Fin certificate.forkCount => Bool))]
    (prior : (t : Subtype Treat) → Level t → ℝ)
    (action : (t : Subtype Treat) → Level t) (bits : Bits inside.length) :
    (∑ state : CanonicalState vis (AssignmentNoise Treat Level)
        (fun _ : Fin certificate.forkCount => Bool),
      if stateAction Treat Level state = action ∧ certificate.layout.bits state = bits then
        ∏ q, tokenWeight Treat Level prior q (sourceNoise state q)
      else 0) =
      experimentMass (JointWitness.jointMass prior) (action, bits) := by
  let : DecidableEq (Token vis (Fin certificate.forkCount)) :=
    fun a b => Classical.propDecidable (a = b)
  let f (state : CanonicalState vis (AssignmentNoise Treat Level)
      (fun _ : Fin certificate.forkCount => Bool)) : ℝ :=
    if stateAction Treat Level state = action ∧ certificate.layout.bits state = bits then
      ∏ q, tokenWeight Treat Level prior q (sourceNoise state q)
    else 0
  calc
    _ = ∑ u : ((t : Subtype Treat) → Level t) × (Token vis (Fin certificate.forkCount) → Bool),
        f (sampleState Treat Level u.1 u.2) :=
      (Fintype.sum_equiv (sampleStateEquiv Treat Level) _ f (fun _ => rfl)).symm
    _ = ∑ u : ((t : Subtype Treat) → Level t) × (Token vis (Fin certificate.forkCount) → Bool),
        if u.1 = action ∧ (fun j => u.2 (certificate.slots j)) = bits then
          JointWitness.jointMass prior u.1 * ∏ _ : Token vis (Fin certificate.forkCount), (2 : ℝ)⁻¹
        else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [f, sample_parity_bits Treat Level, sample_product]
      rfl
    _ = _ := action_and_selected_bits_mass certificate.slots (JointWitness.jointMass prior) action bits

variable [Fintype Full] [DecidableEq Full]

/-- The same joint cell mass holds for the corresponding coordinates in the
original full-DAG product noise law after regrouping at hidden apices. -/
theorem full_selected_mass {r w y : Obs vis} {inside : List (Obs vis)}
    (certificate : ProjectedLayout g vis (AssignmentNoise Treat Level)
      (fun _ noise => noise.1) r w y inside)
    [Fintype (CanonicalState vis (AssignmentNoise Treat Level)
      (fun _ : Fin certificate.forkCount => Bool))]
    [Fintype ((x : Full) → FullNoise (projectionRoutes certificate.forks)
      (AssignmentNoise Treat Level) (fun _ : Fin certificate.forkCount => Bool) x)]
    (prior : (t : Subtype Treat) → Level t → ℝ)
    (action : (t : Subtype Treat) → Level t) (bits : Bits inside.length) :
    let d := projectionRoutes certificate.forks
    (∑ noise : (x : Full) → FullNoise d (AssignmentNoise Treat Level)
        (fun _ : Fin certificate.forkCount => Bool) x,
      let state := ungroupNoise d noise
      if stateAction Treat Level state = action ∧ certificate.layout.bits state = bits then
        ∏ x, fullNoiseWeight d (tokenWeight Treat Level prior) x (noise x)
      else 0) = experimentMass (JointWitness.jointMass prior) (action, bits) := by
  dsimp only
  let d := projectionRoutes certificate.forks
  calc
    _ = ∑ state : CanonicalState vis (AssignmentNoise Treat Level)
        (fun _ : Fin certificate.forkCount => Bool),
      if stateAction Treat Level state = action ∧ certificate.layout.bits state = bits then
        ∏ q, tokenWeight Treat Level prior q (sourceNoise state q)
      else 0 := by
        symm
        apply Fintype.sum_equiv (noiseGrouping d)
        intro state
        change (if stateAction Treat Level state = action ∧ certificate.layout.bits state = bits then
          ∏ q, tokenWeight Treat Level prior q (sourceNoise state q) else 0) =
          (if stateAction Treat Level (ungroupNoise d (groupNoise d state)) = action ∧
            certificate.layout.bits (ungroupNoise d (groupNoise d state)) = bits then
          ∏ x, fullNoiseWeight d (tokenWeight Treat Level prior) x (groupNoise d state x) else 0)
        rw [ungroup_group, productWeights_group]
    _ = _ := canonical_selected_mass Treat Level certificate prior action bits

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.sampleStateEquiv
#print axioms NPAdjustment.JointParity.sample_product
#print axioms NPAdjustment.JointParity.sample_parity_bits
#print axioms NPAdjustment.JointParity.canonical_selected_mass
#print axioms NPAdjustment.JointParity.full_selected_mass
