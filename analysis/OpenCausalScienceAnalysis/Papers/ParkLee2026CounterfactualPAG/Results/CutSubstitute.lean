import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutPrefix
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutModels

/-!
# Instantiating symbolic CUT rows

One coordinate of an assignment decodes every occurrence of the same
free index. The interpretation of a literal is independent of that
coordinate. No injectivity assumption is needed in this direction.
-/
noncomputable section

namespace CtfLean.CutPrefix

open Mec Mec.CtfMec.CutSuccess Mec.CtfMec.FactorId Mec.CtfMec.FactorId.Conflicts
open UniformEvidenceReduction CutModels BowDownward
open scoped Classical

variable {n : ℕ} {I B : Type} {X : Fin n → Type} {P : PMG n}
  {q : Query I B X} {s : Plan q} {β : Fin n → ℕ} {k : ℕ} {R : Diagram (Fin n)}
  {v : ℕ → ∀ x, Option (X x)} {H : Parents n}

def substitute (a : NamedAlphabet X) (f : Values a.carrier)
    (w : Fin n) (term : Option (X w)) : a.carrier w :=
  (term.map (a.interpret w)).getD (f w)

theorem renamed_prescribed (a : NamedAlphabet X) (s : Plan q) (x w : Fin n) :
    prescribed (renamePlan a s) x w = (prescribed s x w).map (a.interpret w) := by
  unfold prescribed
  by_cases same : q.bucket w = q.bucket x
  · simp [renameQuery,same]
  · cases pick : q.pick (q.bucket x) with
    | none => simp [renameQuery,same,pick]
    | some i =>
      cases slot : s i w <;> simp [renameQuery,same,pick,renamePlan,slot,kind]

theorem substitute_output (a : NamedAlphabet X) {f : Values a.carrier}
    (givenEq : ∀ w, Given q w → f w = a.interpret w (q.want w)) (w : Fin n) :
    substitute a f w (output q w) = f w := by
  by_cases given : Given q w
  · simp [substitute,output,given,givenEq w given]
  · simp [substitute,output,given]

theorem substitute_row (a : NamedAlphabet X) {f : Values a.carrier}
    (givenEq : ∀ w, Given q w → f w = a.interpret w (q.want w)) (x w : Fin n) :
    substitute a f w (labels s x w) = row (renamePlan a s) f x w := by
  unfold labels row
  rw [renamed_prescribed]
  cases prescribed s x w with
  | none => exact substitute_output a givenEq w
  | some _ => rfl

/-- Symbolic assignments work for every compatible assignment of the
free response variables in the enlarged domains. -/
theorem substitute_checks (a : NamedAlphabet X) {f : Values a.carrier}
    (givenEq : ∀ w, Given q w → f w = a.interpret w (q.want w))
    (one : Check1 P (retained q) β (labels s) (output q))
    (two : Check2 P (retained q) β (labels s) (output q) v k) :
    Check1 P (retained q) β (row (renamePlan a s) f) f ∧
      Check2 P (retained q) β (row (renamePlan a s) f) f
        (fun i w => substitute a f w (v i w)) k := by
  constructor
  · intro x hx w hw same edge
    rw [← substitute_row a givenEq,one x hx w hw same edge,substitute_output a givenEq]
  · intro i hi x hx
    obtain ⟨out,inputs⟩ := two i hi x hx
    refine ⟨(congrArg (substitute a f x) out).trans (substitute_output a givenEq x),?_⟩
    intro w edge outside
    exact (congrArg (substitute a f w) (inputs w edge outside)).trans (substitute_row a givenEq x w)

/-- After successful CUT only the symbolic prefix test is needed. Each
summand then satisfies both concrete assignment tests. -/
theorem assembled_checks (a : NamedAlphabet X) [∀ x, Inhabited (a.carrier x)]
    (F : CutGeometry.Frame R q.bucket) (ord : RetainedOrder R (retained q) β)
    (ok : Success q s H) (two : Check2 P (retained q) β (labels s) (output q) v k)
    (b : Index (renameQuery a q)) :
    let f := assemble (renameQuery a q) b
    Check1 P (retained q) β (row (renamePlan a s) f) f ∧
      Check2 P (retained q) β (row (renamePlan a s) f) f
        (fun i w => substitute a f w (v i w)) k := by
  have valid (w : Fin n) (h : Given q w) :
      assemble (renameQuery a q) b w = a.interpret w (q.want w) := by
    have chosen : Chosen (renameQuery a q) w := ok.given_chosen h
    have given : Given (renameQuery a q) w := h
    rw [assemble,dite_eq_left chosen,dite_eq_left given]
    rfl
  exact substitute_checks a valid (circle_automatic P s F ord) two

#print axioms renamed_prescribed
#print axioms substitute_output
#print axioms substitute_row
#print axioms substitute_checks
#print axioms assembled_checks

end CtfLean.CutPrefix
