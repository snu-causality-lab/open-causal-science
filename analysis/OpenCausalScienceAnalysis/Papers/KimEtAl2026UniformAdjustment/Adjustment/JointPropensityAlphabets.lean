import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityNormalize
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityLayout
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityCodec

/-! Fit a normalized dependence circuit to the original, fixed treatment
alphabets. The chosen treatment is a source or a sink. Its recorded bit
can therefore be stored in two prescribed treatment labels. -/

namespace NPAdjustment.JointPropensity.Circuit

open CtfLean.BowDownward CtfLean.WorldTerms NPAdjustment.FullDagRouting
open NPAdjustment.JointPropensity.Codec NPAdjustment.JointPropensity.Normalize
open scoped Classical

variable {V Raw Report : Type} {g : Graph V} {Z : V → Prop}

noncomputable def oneBitStep (L : Layout g Z Raw Report) :
    LocalStep g (fun _ => block Raw Report) (fun _ => Bool) :=
  fun v b parent => step L v (fun _ => b) parent

theorem oneBit_observational (L : Layout g Z Raw Report) (noise : V → Bool) (v : V) :
    observational (oneBitStep L) noise v = factual L (fun u _ => noise u) v := by
  induction v using (InvImage.wf g.rank Nat.lt_wfRel.wf).induction with
  | h v ih =>
    change runHard (localStepModel (oneBitStep L)) noise (fun _ => none) v =
      runHard (localStepModel (step L)) (fun u _ => noise u) (fun _ => none) v
    rw [runHard.eq_def, runHard.eq_def (localStepModel (step L))]
    change step L v (fun _ => noise v) (fun p (_ : g.parent p v) => observational (oneBitStep L) noise p) =
      step L v (fun _ => noise v) (fun p _ => factual L (fun u _ => noise u) p)
    have inputs : (fun p (_ : g.parent p v) => observational (oneBitStep L) noise p) =
        fun p (_ : g.parent p v) => factual L (fun u _ => noise u) p := by
      funext p hp
      exact ih p (g.parentBefore hp)
    rw [inputs]

private theorem route_to_source {x v : V} (noParent : ∀ p, ¬ g.parent p v)
    (path : Route g Z x v) : x = v := by
  cases path with
  | refl => rfl
  | tail _ link => exact False.elim (noParent _ link.1)

private noncomputable def sourceBlock (L : Layout g Z Raw Report) (v : V) (b : Bool) :
    block Raw Report := by
  classical
  exact (fun r => if L.source r = v then b else false, fun _ => false)

private theorem behavior_at_source (L : Layout g Z Raw Report) (noise : V → Bool)
    (v : V) (outside : ¬ Z v) (noParent : ∀ p, ¬ g.parent p v) :
    factual L (fun u _ => noise u) v = sourceBlock L v (noise v) := by
  classical
  apply Prod.ext
  · funext r
    by_cases equal : L.source r = v
    · have reaches : Route g Z (L.source r) v := equal ▸ Ancestor.refl _
      rw [(factual_correct L (fun u _ => noise u) v).1 r reaches outside]
      simp [sourceBlock, rootValue, equal]
    · have unreachable : ¬ Route g Z (L.source r) v := fun p => equal (route_to_source noParent p)
      unfold factual
      rw [runHard.eq_def]
      change (if Z v then false else rawInput L r v (fun _ => noise v) _) = _
      rw [ite_eq_right outside]
      simp only [rawInput, dite_eq_right equal, dite_eq_right unreachable, sourceBlock, ite_eq_right equal]
  · funext r
    by_cases equal : L.gate r = v
    · have reaches : Route g Z (L.gate r) v := equal ▸ Ancestor.refl _
      rw [(factual_correct L (fun u _ => noise u) v).2 r reaches]
      have l : L.source (L.left r) = v := route_to_source noParent (equal ▸ L.leftArrives r)
      have h : L.source (L.right r) = v := route_to_source noParent (equal ▸ L.rightArrives r)
      simp [sourceBlock, reportValue, rootValue, l, h]
    · exact unavailable_report_masked L _ v r (fun p => equal (route_to_source noParent p))

def cutGraph (g : Graph V) (A : V → Prop) (start : V) (mark : Bool) : Graph V where
  parent := endpointCut g.parent A start mark
  rank := g.rank
  parentBefore e := g.parentBefore e.1

variable {A : V → Prop} {start stop : V} {mark : Bool} {n : ℕ} {D : V → Type}

private noncomputable def encoded
    (nonTreatment : ∀ v, ¬ A v → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, A v → Bool ↪ D v) (v : V) (row : block (Fin (n + 1)) (Fin n)) : D v := by
  classical
  exact if h : A v then treatment v h (row.1 0) else nonTreatment v h row

private noncomputable def decoded (L : Layout (cutGraph g A start mark) Z (Fin (n + 1)) (Fin n))
    (nonTreatment : ∀ v, ¬ A v → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, A v → Bool ↪ D v) (v : V) (value : D v) : block (Fin (n + 1)) (Fin n) := by
  classical
  exact if h : A v then sourceBlock L v (if value = treatment v h true then true else false)
    else (nonTreatment v h).symm value

private theorem decode_encode_bool {α : Type} (e : Bool ↪ α) (b : Bool) :
    (if e b = e true then true else false) = b := by
  classical
  cases b with
  | false => simp [show e false ≠ e true from fun h => Bool.noConfusion (e.injective h)]
  | true => simp

private theorem roundTrip_at_parent
    (w : Numbered (cutGraph g A start mark) Z start stop n)
    (allOutside : ∀ v, A v → ¬ Z v)
    (nonTreatment : ∀ v, ¬ A v → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, A v → Bool ↪ D v) (noise : V → Bool)
    (p v : V) (arrow : (cutGraph g A start mark).parent p v) :
    decoded w.layout nonTreatment treatment p
      (encoded nonTreatment treatment p (factual w.layout (fun u _ => noise u) p)) =
        factual w.layout (fun u _ => noise u) p := by
  classical
  by_cases hp : A p
  · rcases (show endpointCut g.parent A start mark p v from arrow).2.1 with absent | ⟨rfl, rfl⟩
    · exact (absent hp).elim
    have noParent (u : V) : ¬ (cutGraph g A p false).parent u p := by
      intro e
      rcases (show endpointCut g.parent A p false u p from e).2.2 with absent | ⟨_, impossible⟩
      · exact absent hp
      · cases impossible
    have fixed := behavior_at_source w.layout noise p (allOutside p hp) noParent
    have origin : w.apex 0 = p := route_to_source noParent w.starts
    have first : (sourceBlock w.layout p (noise p)).1 0 = noise p := by
      change (if w.apex 0 = p then noise p else false) = _
      exact ite_eq_left origin
    unfold decoded encoded
    simp only [dite_eq_left hp]
    rw [decode_encode_bool, fixed, first]
  · simp only [decoded, encoded, dite_eq_right hp, Equiv.symm_apply_apply]

/-- The recoded local mechanism has arbitrary specified treatment alphabets
with two chosen labels. Only the first trek bit persists at the treatment
endpoint; all nontreatment variables keep their original circuit state. -/
noncomputable def prescribedStep (w : Numbered (cutGraph g A start mark) Z start stop n)
    (nonTreatment : ∀ v, ¬ A v → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, A v → Bool ↪ D v) : LocalStep g D (fun _ => Bool) :=
  liftStep (g := g) (cut := cutGraph g A start mark) (fun _ _ e => e.1)
    (recodeStep (oneBitStep w.layout) (encoded nonTreatment treatment)
    (decoded w.layout nonTreatment treatment))

theorem prescribed_observational (w : Numbered (cutGraph g A start mark) Z start stop n)
    (allOutside : ∀ v, A v → ¬ Z v)
    (nonTreatment : ∀ v, ¬ A v → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, A v → Bool ↪ D v) (noise : V → Bool) (v : V) :
    observational (prescribedStep w nonTreatment treatment) noise v =
      encoded nonTreatment treatment v (factual w.layout (fun u _ => noise u) v) := by
  unfold prescribedStep
  rw [lift_observational]
  have roundTrip (p v' : V) (arrow : (cutGraph g A start mark).parent p v') :
      decoded w.layout nonTreatment treatment p
        (encoded nonTreatment treatment p (observational (oneBitStep w.layout) noise p)) =
        observational (oneBitStep w.layout) noise p := by
    rw [oneBit_observational]
    exact roundTrip_at_parent w allOutside nonTreatment treatment noise p v' arrow
  rw [recode_observational _ _ _ _ roundTrip, oneBit_observational]

theorem prescribed_at_nontreatment (w : Numbered (cutGraph g A start mark) Z start stop n)
    (allOutside : ∀ v, A v → ¬ Z v)
    (nonTreatment : ∀ v, ¬ A v → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, A v → Bool ↪ D v) (noise : V → Bool) {v : V} (outside : ¬ A v) :
    observational (prescribedStep w nonTreatment treatment) noise v =
      nonTreatment v outside (factual w.layout (fun u _ => noise u) v) := by
  classical
  rw [prescribed_observational w allOutside]
  simp only [encoded, dite_eq_right outside]

theorem prescribed_at_treatment (w : Numbered (cutGraph g A start mark) Z start stop n)
    (allOutside : ∀ v, A v → ¬ Z v)
    (nonTreatment : ∀ v, ¬ A v → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, A v → Bool ↪ D v) (noise : V → Bool) {v : V} (inside : A v) :
    observational (prescribedStep w nonTreatment treatment) noise v =
      treatment v inside ((factual w.layout (fun u _ => noise u) v).1 0) := by
  classical
  rw [prescribed_observational w allOutside]
  simp only [encoded, dite_eq_left inside]

end NPAdjustment.JointPropensity.Circuit

#print axioms NPAdjustment.JointPropensity.Circuit.oneBit_observational
#print axioms NPAdjustment.JointPropensity.Circuit.prescribed_observational
