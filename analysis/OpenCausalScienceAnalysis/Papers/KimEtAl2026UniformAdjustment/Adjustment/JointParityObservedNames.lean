import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityMarkov
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityAlphabets
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCommonModel

/-! Read the treatment labels and covariate profiles of the routed model
as the actual coordinate tuples used by the common model. -/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting Adjustment.GlobalMarkov
open NPAdjustment.JointCommonModel NPAdjustment.GlobalMarkovLink NPAdjustment.JointObservedVariance

variable {n : ℕ} {Root : Type} {g : Graph (Fin n)} {vis : Fin n → Prop}
variable {Value Noise : Fin n → Type} {RootValue : Root → Type}
variable {d : Routes g vis Root} {A : Fin n → Prop}

def observedActionNames (label : Fin n → Type) (seen : ∀ v, A v → vis v) :
    ((t : Subtype (ProjectedTreat vis A)) → label t.val.val) ≃ JointAction A label where
  toFun a t := a ⟨⟨t.val, seen t.val t.property⟩, t.property⟩
  invFun a t := a ⟨t.val.val, t.property⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

theorem routed_observed_partition (m : Canonical d Value Noise RootValue)
    (selected : Fin n → Prop) (visible : ∀ v, selected v → vis v)
    (s t : RoutedState d Noise RootValue) :
    obs (routedObservations m) selected s = obs (routedObservations m) selected t ↔
      (fun v : {v : Obs vis // selected v.val} => observedOutput m s (fun _ => none) v.val) =
        (fun v : {v : Obs vis // selected v.val} => observedOutput m t (fun _ => none) v.val) := by
  constructor
  · intro equal
    funext v
    have h := congrFun equal ⟨v.val.val, mask_true.mpr v.property⟩
    rw [routed_observed_read, routed_observed_read]
    exact congrArg (cast (fullValue_visible d v.val.val v.val.property)) h
  · intro equal
    funext v
    let seen : vis v.val := visible v.val (mask_true.mp v.property)
    have decoded := congrFun equal ⟨⟨v.val, seen⟩, mask_true.mp v.property⟩
    change observedOutput m s (fun _ => none) ⟨v.val, seen⟩ =
      observedOutput m t (fun _ => none) ⟨v.val, seen⟩ at decoded
    rw [routed_observed_read, routed_observed_read] at decoded
    exact (Equiv.cast (fullValue_visible d v.val seen)).injective decoded

theorem witnessOutcome_injective (label : Fin n → Type) (two : ∀ v, A v → Bool ↪ label v)
    (y : Obs vis) (outside : ¬ A y.val) : Function.Injective (witnessOutcome label two y) := by
  have onto : Function.Surjective (witnessEncode label two y) := by
    unfold witnessEncode
    rw [dite_eq_right outside]
    exact (binaryAlphabet label y.val outside).surjective
  intro p q equal
  obtain ⟨a, rfl⟩ := onto p
  obtain ⟨b, rfl⟩ := onto q
  rw [witnessOutcome_encode, witnessOutcome_encode] at equal
  have h : a = b := by
    cases a <;> cases b
    · rfl
    · norm_num [Parity.spin] at equal
    · norm_num [Parity.spin] at equal
    · rfl
  exact congrArg (witnessEncode label two y) h

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.routed_observed_partition
#print axioms NPAdjustment.JointParity.witnessOutcome_injective
