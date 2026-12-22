import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityComparison

/-! The parity witness uses the prescribed treatment alphabets and binary
states at other observed vertices. -/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting
open scoped Classical

variable {V : Type} {vis : V → Prop} {A : V → Prop}

noncomputable def witnessAlphabet (A : V → Prop) (T : V → Type) (v : V) : Type :=
  if A v then T v else Bool

noncomputable instance (T : V → Type) [∀ v, Fintype (T v)] (v : V) :
    Fintype (witnessAlphabet A T v) := by
  by_cases treated : A v
  · rw [witnessAlphabet, ite_eq_left treated]
    infer_instance
  · rw [witnessAlphabet, ite_eq_right treated]
    infer_instance

noncomputable def treatmentAlphabet (T : V → Type) (v : V) (treated : A v) :
    T v ≃ witnessAlphabet A T v :=
  Equiv.cast (ite_eq_left treated).symm

noncomputable def binaryAlphabet (T : V → Type) (v : V) (outside : ¬ A v) :
    Bool ≃ witnessAlphabet A T v :=
  Equiv.cast (ite_eq_right outside).symm

noncomputable def witnessEncode (T : V → Type) (two : ∀ v, A v → Bool ↪ T v)
    (v : Obs vis) : Bool ↪ witnessAlphabet A T v.val :=
  if treated : A v.val then (two v.val treated).trans (treatmentAlphabet T v.val treated).toEmbedding
  else (binaryAlphabet T v.val treated).toEmbedding

noncomputable def witnessDecode (T : V → Type) (two : ∀ v, A v → Bool ↪ T v)
    (v : Obs vis) (x : witnessAlphabet A T v.val) : Bool :=
  decide (x = witnessEncode T two v true)

theorem witnessDecode_encode (T : V → Type) (two : ∀ v, A v → Bool ↪ T v)
    (v : Obs vis) (b : Bool) : witnessDecode T two v (witnessEncode T two v b) = b := by
  cases b with
  | false =>
    have distinct : witnessEncode T two v false ≠ witnessEncode T two v true :=
      fun equal => Bool.false_ne_true ((witnessEncode T two v).injective equal)
    simp [witnessDecode, distinct]
  | true => simp [witnessDecode]

noncomputable def witnessOutcome (T : V → Type) (two : ∀ v, A v → Bool ↪ T v)
    (v : Obs vis) (a : witnessAlphabet A T v.val) : ℝ :=
  Parity.spin (witnessDecode T two v a)

theorem witnessOutcome_encode (T : V → Type) (two : ∀ v, A v → Bool ↪ T v)
    (v : Obs vis) (b : Bool) : witnessOutcome T two v (witnessEncode T two v b) = Parity.spin b := by
  rw [witnessOutcome, witnessDecode_encode]

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.witnessDecode_encode
#print axioms NPAdjustment.JointParity.witnessOutcome_encode
