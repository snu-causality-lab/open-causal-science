module
public import Std

/-! Variable roles for a source kernel `P(A | do(B), C)`. -/

namespace OpenCausalScience.Identification

@[expose] public section

structure SourceKernel (n : Nat) where
  outcomes : Fin n → Bool
  interventions : Fin n → Bool
  conditioned : Fin n → Bool

namespace SourceKernel

variable {n : Nat}

def inside (variables keep : Fin n → Bool) : Bool :=
  (List.finRange n).all fun v => !variables v || keep v

theorem inside_iff (variables keep : Fin n → Bool) :
    inside variables keep = true ↔ ∀ v, variables v = true → keep v = true := by
  simp only [inside, List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro h v selected
    simpa [selected] using h v
  · intro h v
    cases hv : variables v
    · rfl
    · simpa [hv] using h v hv

def rolesRetained (source : SourceKernel n) (keep : Fin n → Bool) : Bool :=
  inside (fun v => source.interventions v || source.conditioned v) keep

def restrict (source : SourceKernel n) (keep : Fin n → Bool) : Option (SourceKernel n) :=
  if source.rolesRetained keep && (List.finRange n).any (fun v => source.outcomes v && keep v) then
    some { source with outcomes := fun v => source.outcomes v && keep v }
  else none

theorem restrict_eq_some_iff (source result : SourceKernel n) (keep : Fin n → Bool) :
    source.restrict keep = some result ↔
      (∀ v, source.interventions v = true ∨ source.conditioned v = true → keep v = true) ∧
      (∃ v, source.outcomes v = true ∧ keep v = true) ∧
      { source with outcomes := fun v => source.outcomes v && keep v } = result := by
  simp [restrict, rolesRetained, Bool.and_eq_true, inside_iff, and_assoc]

end SourceKernel
end
end OpenCausalScience.Identification
