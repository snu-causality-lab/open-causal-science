import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityAssignment

/-! The finite routed parity experiment supplies the original observed treatment, outcome, and adjustment fields. -/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting NPAdjustment.JointFiniteProxy
open scoped Classical BigOperators

variable {Full : Type} {vis : Full → Prop} {g : Graph Full}
variable {Value : Full → Type}
variable {Treat : Obs vis → Prop} {Level : Subtype Treat → Type}

noncomputable def experimentFallback (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (x : Obs vis) (noise : AssignmentNoise Treat Level x.val) :
    Value x.val :=
  if h : Treat x then encodeAction ⟨x, h⟩ (noise.2 ⟨⟨x, h⟩, rfl⟩) else fixed x

variable {r w y : Obs vis} {inside : List (Obs vis)}
variable (certificate : ProjectedLayout g vis (AssignmentNoise Treat Level)
  (fun _ noise => noise.1) r w y inside)

abbrev OriginalNoise :=
  (x : Full) → FullNoise (projectionRoutes certificate.forks) (AssignmentNoise Treat Level)
    (fun _ : Fin certificate.forkCount => Bool) x

noncomputable def originalRead (noise : OriginalNoise certificate) :
    ((t : Subtype Treat) → Level t) × Bits inside.length :=
  let source := ungroupNoise (projectionRoutes certificate.forks) noise
  (stateAction Treat Level source, certificate.layout.bits source)

noncomputable def factualRow
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (noise : OriginalNoise certificate) :
    (x : Obs vis) → Value x.val :=
  observedOutput (certificate.layout.model encode decode (experimentFallback encodeAction fixed))
    noise (fun _ => none)

private theorem factualRow_from_canonical
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (noise : OriginalNoise certificate) :
    factualRow certificate encode decode encodeAction fixed noise =
      runHard (certificate.layout.model encode decode (experimentFallback encodeAction fixed)).toModel
        (ungroupNoise (projectionRoutes certificate.forks) noise) (fun _ => none) := by
  unfold factualRow
  have equal := projection_realization_hard certificate.forks
    (certificate.layout.model encode decode (experimentFallback encodeAction fixed))
    (ungroupNoise (projectionRoutes certificate.forks) noise) (fun _ => none)
  rwa [group_ungroup] at equal

theorem factualRow_reports
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (noise : OriginalNoise certificate)
    (i : Fin (inside.length + 1)) :
    factualRow certificate encode decode encodeAction fixed noise (certificate.layout.reporter i) =
      encode _ (reports (originalRead certificate noise).2 i) := by
  rw [factualRow_from_canonical]
  exact certificate.layout.factual_report encode decode encoded (experimentFallback encodeAction fixed)
    (ungroupNoise (projectionRoutes certificate.forks) noise) i

theorem factualRow_outcome
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (noise : OriginalNoise certificate) :
    factualRow certificate encode decode encodeAction fixed noise y =
      encode y ((originalRead certificate noise).2 (Fin.last inside.length)) := by
  rw [factualRow_from_canonical]
  let result (v : Obs vis) : Prop :=
    runHard (certificate.layout.model encode decode (experimentFallback encodeAction fixed)).toModel
      (ungroupNoise (projectionRoutes certificate.forks) noise) (fun _ => none) v =
        encode v ((originalRead certificate noise).2 (Fin.last inside.length))
  have proved : result (certificate.layout.suffix (Fin.last certificate.length)) :=
    certificate.layout.factual_suffix encode decode encoded (experimentFallback encodeAction fixed)
      (ungroupNoise (projectionRoutes certificate.forks) noise) (Fin.last certificate.length)
  exact Eq.mp (congrArg result certificate.outcome_eq) proved

theorem factualRow_outside
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (noise : OriginalNoise certificate)
    (x : Obs vis)
    (outside : ∀ k, Sum.elim certificate.layout.reporter certificate.layout.suffix k ≠ x) :
    factualRow certificate encode decode encodeAction fixed noise x =
      experimentFallback encodeAction fixed x
        ((ungroupNoise (projectionRoutes certificate.forks) noise).1 x) := by
  rw [factualRow_from_canonical]
  exact certificate.layout.factual_other encode decode (experimentFallback encodeAction fixed)
    (ungroupNoise (projectionRoutes certificate.forks) noise) x outside

theorem factualRow_action
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (noise : OriginalNoise certificate)
    (outside : ∀ (t : Subtype Treat) k,
      Sum.elim certificate.layout.reporter certificate.layout.suffix k ≠ t.val)
    (t : Subtype Treat) :
    factualRow certificate encode decode encodeAction fixed noise t.val =
      encodeAction t ((originalRead certificate noise).1 t) := by
  rw [factualRow_outside certificate encode decode encodeAction fixed noise t.val (outside t)]
  unfold experimentFallback originalRead stateAction
  rw [dite_eq_left t.property]

/-- The covariate trace retains only the reports actually measured by the
original adjustment set. Every other eligible covariate is constant. -/
def retain (z : Obs vis → Prop) (b : Bits inside.length) :
    {i : Fin (inside.length + 1) // z (certificate.layout.reporter i)} → Bool :=
  fun i => b i.val

theorem observed_covariate_partition
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (x : Obs vis) → Value x.val) (z : Obs vis → Prop)
    (noTreatment : ∀ x, z x → ¬ Treat x) (noSuffix : ∀ i, ¬ z (certificate.layout.suffix i))
    (a b : OriginalNoise certificate) :
    (fun x : Subtype z => factualRow certificate encode decode encodeAction fixed a x.val) =
      (fun x : Subtype z => factualRow certificate encode decode encodeAction fixed b x.val) ↔
    retain certificate z (reports (originalRead certificate a).2) =
      retain certificate z (reports (originalRead certificate b).2) := by
  constructor
  · intro h
    funext i
    have equal := congrFun h ⟨certificate.layout.reporter i.val, i.property⟩
    change factualRow certificate encode decode encodeAction fixed a (certificate.layout.reporter i.val) =
      factualRow certificate encode decode encodeAction fixed b (certificate.layout.reporter i.val) at equal
    rw [factualRow_reports certificate encode decode encoded, factualRow_reports certificate encode decode encoded]
      at equal
    have recovered := congrArg (decode (certificate.layout.reporter i.val)) equal
    simpa only [retain, encoded] using recovered
  · intro h
    funext x
    obtain ⟨x, hx⟩ := x
    change factualRow certificate encode decode encodeAction fixed a x =
      factualRow certificate encode decode encodeAction fixed b x
    by_cases reported : ∃ i, certificate.layout.reporter i = x
    · obtain ⟨i, rfl⟩ := reported
      rw [factualRow_reports certificate encode decode encoded, factualRow_reports certificate encode decode encoded]
      exact congrArg (encode _) (congrFun h ⟨i, hx⟩)
    · have outside (k : Fin (inside.length + 1) ⊕ Fin (certificate.length + 1)) :
          Sum.elim certificate.layout.reporter certificate.layout.suffix k ≠ x := by
        cases k with
        | inl i => exact fun same => reported ⟨i, same⟩
        | inr i =>
          intro same
          change certificate.layout.suffix i = x at same
          exact noSuffix i (same.symm ▸ hx)
      rw [factualRow_outside certificate encode decode encodeAction fixed a x outside,
        factualRow_outside certificate encode decode encodeAction fixed b x outside]
      simp [experimentFallback, noTreatment x hx]

variable [DecidableEq Full] [Fintype (Obs vis)]
variable [∀ x, Fintype (ActualAt Treat x)]

theorem originalLocalMass_positive (prior : (t : Subtype Treat) → Level t → ℝ)
    (positive : ∀ t a, 0 < prior t a) (x : Full)
    (noise : FullNoise (projectionRoutes certificate.forks) (AssignmentNoise Treat Level)
      (fun _ : Fin certificate.forkCount => Bool) x) :
      0 < fullNoiseWeight (projectionRoutes certificate.forks) (tokenWeight Treat Level prior) x noise := by
  unfold fullNoiseWeight
  apply Finset.prod_pos
  intro q _
  have token_positive (q : Token vis (Fin certificate.forkCount))
      (value : Message vis (AssignmentNoise Treat Level) (fun _ : Fin certificate.forkCount => Bool) q) :
      0 < tokenWeight Treat Level prior q value := by
    cases q with
    | inl x =>
      exact mul_pos (by norm_num) (Finset.prod_pos fun t _ => positive t.val (value.2 t))
    | inr _ => norm_num [tokenWeight]
  exact token_positive _ _

variable [Fintype Full]

noncomputable def originalMass (prior : (t : Subtype Treat) → Level t → ℝ)
    (noise : OriginalNoise certificate) : ℝ :=
  ∏ x, fullNoiseWeight (projectionRoutes certificate.forks) (tokenWeight Treat Level prior) x (noise x)

theorem originalMass_positive (prior : (t : Subtype Treat) → Level t → ℝ)
    (positive : ∀ t a, 0 < prior t a) (noise : OriginalNoise certificate) :
    0 < originalMass certificate prior noise := by
  unfold originalMass
  exact Finset.prod_pos (fun x _ => originalLocalMass_positive certificate prior positive x (noise x))

variable [Fintype (Subtype Treat)] [DecidableEq (Subtype Treat)] [∀ t, Fintype (Level t)]
variable [Fintype (CanonicalState vis (AssignmentNoise Treat Level)
  (fun _ : Fin certificate.forkCount => Bool))]
variable [Fintype (OriginalNoise certificate)]

theorem originalMass_normalized (prior : (t : Subtype Treat) → Level t → ℝ)
    (normalized : ∀ t, ∑ a, prior t a = 1) :
    ∑ noise, originalMass certificate prior noise = 1 := by
  classical
  let ideal := experimentMass (n := inside.length) (JointWitness.jointMass prior)
  have push (j : ((t : Subtype Treat) → Level t) × Bits inside.length) :
      (∑ noise, if originalRead certificate noise = j then originalMass certificate prior noise else 0) =
        ideal j := by
    obtain ⟨action, bits⟩ := j
    simpa only [originalRead, originalMass, ideal, Prod.mk.injEq] using
      full_selected_mass Treat Level certificate prior action bits
  have normalized_ideal : ∑ j, ideal j = 1 := by
    unfold ideal
    rw [Fintype.sum_prod_type]
    simp only [experimentMass, ← Finset.mul_sum, uniformWeight_normalized, mul_one]
    unfold JointWitness.jointMass
    rw [← Fintype.prod_sum (fun t a => prior t a)]
    simp [normalized]
  calc
    _ = ∑ j, ideal j := by
      simpa only [mul_one] using sum_pushforward (originalRead certificate)
        (originalMass certificate prior) ideal push (fun _ => 1)
    _ = 1 := normalized_ideal

omit [DecidableEq (Subtype Treat)] [∀ t, Fintype (Level t)]
  [Fintype (CanonicalState vis (AssignmentNoise Treat Level)
    (fun _ : Fin certificate.forkCount => Bool))] in
/-- Every action has a positive cell within every supported value of any
allowed original covariate set, including variables off the witness path. -/
theorem original_action_cell_positive
    (prior : (t : Subtype Treat) → Level t → ℝ) (positive : ∀ t a, 0 < prior t a)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (decodeAction : (t : Subtype Treat) → Value t.val.val → Level t)
    (actionDecoded : ∀ t a, decodeAction t (encodeAction t a) = a)
    (fixed : (x : Obs vis) → Value x.val)
    (outside : ∀ (t : Subtype Treat) k,
      Sum.elim certificate.layout.reporter certificate.layout.suffix k ≠ t.val)
    (z : Obs vis → Prop) (noTreatment : ∀ x, z x → ¬ Treat x)
    (noSuffix : ∀ i, ¬ z (certificate.layout.suffix i))
    (action : (t : Subtype Treat) → Level t) (factual : OriginalNoise certificate) :
    let mass := originalMass certificate prior
    let row := factualRow certificate encode decode encodeAction fixed
    let act := fun noise t => decodeAction t (row noise t.val)
    let cov := fun noise (v : Subtype z) => row noise v.val
    0 < cellMass mass act cov action (cov factual) := by
  classical
  dsimp only
  let mass := originalMass certificate prior
  let row := factualRow certificate encode decode encodeAction fixed
  let read := originalRead certificate
  let d := projectionRoutes certificate.forks
  let source := ungroupNoise d factual
  let state := sampleState Treat Level action (stateBits Treat Level source)
  let noise := groupNoise d state
  have source_eq : ungroupNoise d noise = state := ungroup_group d state
  have sameBits : (read noise).2 = (read factual).2 := by
    change certificate.layout.bits (ungroupNoise d noise) = certificate.layout.bits source
    rw [source_eq, sample_parity_bits]
    funext i
    exact (certificate.bits_eq source i).symm
  have newAction : (fun t => decodeAction t (row noise t.val)) = action := by
    funext t
    change decodeAction t (factualRow certificate encode decode encodeAction fixed noise t.val) = _
    rw [factualRow_action certificate encode decode encodeAction fixed noise outside, actionDecoded]
    change stateAction Treat Level (ungroupNoise d noise) t = action t
    rw [source_eq]
    rfl
  have sameCov :
      (fun v : Subtype z => row noise v.val) = (fun v : Subtype z => row factual v.val) := by
    apply (observed_covariate_partition certificate encode decode encoded encodeAction fixed z
      noTreatment noSuffix noise factual).mpr
    rw [sameBits]
  unfold cellMass
  apply Finset.sum_pos'
  · intro u _
    split
    · exact (originalMass_positive certificate prior positive u).le
    · exact le_rfl
  · refine ⟨noise, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left ⟨newAction, sameCov⟩]
    exact originalMass_positive certificate prior positive noise

/-- The finite original-DAG law strictly favors the set containing all path
reports. The other set omits at least one report and cannot condition on the
directed outcome suffix. Only the specified actual treatment kernels are
randomized to avoid cancellation of the fixed contrast. -/
theorem original_graph_strict_precision
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (decodeAction : (t : Subtype Treat) → Value t.val.val → Level t)
    (actionDecoded : ∀ t a, decodeAction t (encodeAction t a) = a)
    (readY : Value y.val → ℝ) (outcomeDecoded : ∀ b, readY (encode y b) = Parity.spin b)
    (fixed : (x : Obs vis) → Value x.val)
    (outside : ∀ (t : Subtype Treat) k,
      Sum.elim certificate.layout.reporter certificate.layout.suffix k ≠ t.val)
    (good bad : Obs vis → Prop)
    (noTreatment : ∀ x, (good x ∨ bad x) → ¬ Treat x)
    (noSuffix : ∀ i, ¬ (good (certificate.layout.suffix i) ∨ bad (certificate.layout.suffix i)))
    (complete : ∀ i, good (certificate.layout.reporter i)) (omitted : Fin (inside.length + 1))
    (missing : ¬ bad (certificate.layout.reporter omitted))
    (t : Subtype Treat) (x z : Level t) (twoLevels : x ≠ z)
    (coeff : ((t : Subtype Treat) → Level t) → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ prior : (t : Subtype Treat) → Level t → ℝ,
      (∀ t a, 0 < prior t a) ∧ (∀ t, ∑ a, prior t a = 1) ∧
      let mass := originalMass certificate prior
      let row := factualRow certificate encode decode encodeAction fixed
      let act := fun noise t => decodeAction t (row noise t.val)
      let result := fun noise => readY (row noise y)
      adjustmentVariance mass act (fun noise (v : Subtype good) => row noise v.val) coeff result <
        adjustmentVariance mass act (fun noise (v : Subtype bad) => row noise v.val) coeff result := by
  classical
  let S := fun i => bad (certificate.layout.reporter i)
  have restricted : ∀ a b, (∀ i, S i → a i = b i) →
      retain certificate bad a = retain certificate bad b := by
    intro _ _ equal
    funext i
    exact equal i.val i.property
  obtain ⟨prior, positive, normalized, strict⟩ := finite_strict_product_variance
    t x z twoLevels omitted S missing (retain certificate bad) restricted coeff nonzero
  refine ⟨prior, positive, normalized, ?_⟩
  dsimp only
  let mass := originalMass certificate prior
  let row := factualRow certificate encode decode encodeAction fixed
  let read := originalRead certificate
  let ideal := experimentMass (n := inside.length) (JointWitness.jointMass prior)
  have action_eq : (fun noise t => decodeAction t (row noise t.val)) = Prod.fst ∘ read := by
    funext noise t
    change decodeAction t (row noise t.val) = (read noise).1 t
    rw [show row noise t.val = encodeAction t ((read noise).1 t) from
      factualRow_action certificate encode decode encodeAction fixed noise outside t, actionDecoded]
  have outcome_eq : (fun noise => readY (row noise y)) = (outcome ∘ Prod.snd) ∘ read := by
    funext noise
    change readY (row noise y) = outcome (read noise).2
    rw [show row noise y = encode y ((read noise).2 (Fin.last inside.length)) from
      factualRow_outcome certificate encode decode encoded encodeAction fixed noise, outcomeDecoded]
    rfl
  have goodPartition (p q : OriginalNoise certificate) :
      (fun v : Subtype good => row p v.val) = (fun v : Subtype good => row q v.val) ↔
        reports (read p).2 = reports (read q).2 := by
    rw [show ((fun v : Subtype good => row p v.val) = (fun v : Subtype good => row q v.val)) ↔
      retain certificate good (reports (read p).2) = retain certificate good (reports (read q).2) from
        observed_covariate_partition certificate encode decode encoded encodeAction fixed good
          (fun x h => noTreatment x (.inl h)) (fun i h => noSuffix i (.inl h)) p q]
    constructor
    · intro h
      funext i
      exact congrFun h ⟨i, complete i⟩
    · intro h
      rw [h]
  have badPartition (p q : OriginalNoise certificate) :
      (fun v : Subtype bad => row p v.val) = (fun v : Subtype bad => row q v.val) ↔
      retain certificate bad (reports (read p).2) = retain certificate bad (reports (read q).2) :=
    observed_covariate_partition certificate encode decode encoded encodeAction fixed bad
      (fun x h => noTreatment x (.inr h)) (fun i h => noSuffix i (.inr h)) p q
  have push (j : ((t : Subtype Treat) → Level t) × Bits inside.length) :
      (∑ noise, if read noise = j then mass noise else 0) = ideal j := by
    obtain ⟨action, bits⟩ := j
    simpa only [read, originalRead, mass, originalMass, ideal, Prod.mk.injEq] using
      full_selected_mass Treat Level certificate prior action bits
  change adjustmentVariance mass (fun noise t => decodeAction t (row noise t.val))
      (fun noise (v : Subtype good) => row noise v.val) coeff (fun noise => readY (row noise y)) <
    adjustmentVariance mass (fun noise t => decodeAction t (row noise t.val))
      (fun noise (v : Subtype bad) => row noise v.val) coeff (fun noise => readY (row noise y))
  rw [action_eq, outcome_eq,
    finite_variance_same_partition mass _ coeff _ _ (fun u => reports (read u).2) goodPartition,
    finite_variance_same_partition mass _ coeff _ _ (fun u => retain certificate bad (reports (read u).2))
      badPartition]
  change adjustmentVariance mass (Prod.fst ∘ read) ((reports ∘ Prod.snd) ∘ read) coeff
      ((outcome ∘ Prod.snd) ∘ read) <
    adjustmentVariance mass (Prod.fst ∘ read) (((retain certificate bad ∘ reports) ∘ Prod.snd) ∘ read)
      coeff ((outcome ∘ Prod.snd) ∘ read)
  rw [adjustmentVariance_pushforward read mass ideal push,
    adjustmentVariance_pushforward read mass ideal push]
  exact strict

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.factualRow_reports
#print axioms NPAdjustment.JointParity.factualRow_outcome
#print axioms NPAdjustment.JointParity.factualRow_action
#print axioms NPAdjustment.JointParity.observed_covariate_partition
#print axioms NPAdjustment.JointParity.original_action_cell_positive
#print axioms NPAdjustment.JointParity.originalMass_normalized
#print axioms NPAdjustment.JointParity.original_graph_strict_precision
