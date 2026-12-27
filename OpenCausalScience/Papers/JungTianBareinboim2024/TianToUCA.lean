module
public import Std

/-! # Grouping Tian factors by the treatment argument

Algorithm 1 groups consecutive conditionals with the same treatment
argument. Here the list carries that argument explicitly. The output
preserves the ordered factor occurrences and their likelihood product.
Source: https://proceedings.neurips.cc/paper_files/paper/2024/file/0c4bc137edaf0eb7f66a87275a8be706-Paper-Conference.pdf
-/

namespace OpenCausalScience.Papers.JungTianBareinboim2024.TianToUCA

@[expose] public section

inductive TreatmentArgument
  | sampled
  | fixed
  deriving DecidableEq

structure Block (V : Type) where
  treatment : TreatmentArgument
  head : V
  tail : List V

variable {V : Type}

def Block.factors (block : Block V) : List (TreatmentArgument × V) :=
  (block.head :: block.tail).map fun v => (block.treatment, v)

def prepend (treatment : TreatmentArgument) (v : V) : List (Block V) → List (Block V)
  | [] => [⟨treatment, v, []⟩]
  | next :: rest =>
    if treatment = next.treatment then ⟨treatment, v, next.head :: next.tail⟩ :: rest
    else ⟨treatment, v, []⟩ :: next :: rest

def group : List (TreatmentArgument × V) → List (Block V)
  | [] => []
  | (treatment, v) :: rest => prepend treatment v (group rest)

theorem flatten_prepend (treatment : TreatmentArgument) (v : V) (blocks : List (Block V)) :
    (prepend treatment v blocks).flatMap Block.factors =
      (treatment, v) :: blocks.flatMap Block.factors := by
  cases blocks with
  | nil => rfl
  | cons next rest =>
    cases next with
    | mk mode head tail =>
      by_cases same : treatment = mode
      · subst mode
        simp [prepend, Block.factors]
      · simp [prepend, Block.factors, same]

theorem flatten_group (factors : List (TreatmentArgument × V)) :
    (group factors).flatMap Block.factors = factors := by
  induction factors with
  | nil => rfl
  | cons factor rest ih =>
    rcases factor with ⟨mode, v⟩
    simp only [group, flatten_prepend, ih]

def likelihood (cell : TreatmentArgument × V → Rat) : List (TreatmentArgument × V) → Rat
  | [] => 1
  | factor :: rest => cell factor * likelihood cell rest

theorem likelihood_append (cell : TreatmentArgument × V → Rat)
    (left right : List (TreatmentArgument × V)) :
    likelihood cell (left ++ right) = likelihood cell left * likelihood cell right := by
  induction left with
  | nil => simp [likelihood, Rat.one_mul]
  | cons factor rest ih => simp [likelihood, ih, Rat.mul_assoc]

def blockLikelihood (cell : TreatmentArgument × V → Rat) : List (Block V) → Rat
  | [] => 1
  | block :: rest => likelihood cell block.factors * blockLikelihood cell rest

theorem block_likelihood_eq (cell : TreatmentArgument × V → Rat) (blocks : List (Block V)) :
    blockLikelihood cell blocks = likelihood cell (blocks.flatMap Block.factors) := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    simp only [blockLikelihood, List.flatMap_cons, likelihood_append, ih]

/-- Equality holds cell by cell, before taking the mean or summing over
the sampled treatment value. -/
theorem group_preserves_likelihood (cell : TreatmentArgument × V → Rat)
    (factors : List (TreatmentArgument × V)) :
    blockLikelihood cell (group factors) = likelihood cell factors := by
  rw [block_likelihood_eq, flatten_group]

def treatmentArgument (inDistrict : V → Bool) (vertex : V) : TreatmentArgument :=
  if inDistrict vertex then .sampled else .fixed

/-- Label the observational prefix through treatment as sampled, then
use its district to label the remaining variables. The outcome is
handled in its own factor. -/
def preOutcomeFactors (inDistrict : V → Bool) (before after : List V) (treatment : V) :
    List (TreatmentArgument × V) :=
  ((before ++ [treatment]).map fun v => (.sampled, v)) ++
    (after.map fun v => (treatmentArgument inDistrict v, v))

def compile (inDistrict : V → Bool) (before after : List V) (treatment outcome : V) :
    List (Block V) :=
  group (preOutcomeFactors inDistrict before after treatment) ++
    [⟨treatmentArgument inDistrict outcome, outcome, []⟩]

theorem compile_preserves_factors (inDistrict : V → Bool) (before after : List V)
    (treatment outcome : V) :
    (compile inDistrict before after treatment outcome).flatMap Block.factors =
      preOutcomeFactors inDistrict before after treatment ++
        [(treatmentArgument inDistrict outcome, outcome)] := by
  simp [compile, List.flatMap_append, flatten_group, Block.factors]

theorem compile_preserves_cell (cell : TreatmentArgument × V → Rat)
    (inDistrict : V → Bool) (before after : List V) (treatment outcome : V) :
    blockLikelihood cell (compile inDistrict before after treatment outcome) =
      likelihood cell (preOutcomeFactors inDistrict before after treatment ++
        [(treatmentArgument inDistrict outcome, outcome)]) := by
  rw [block_likelihood_eq, compile_preserves_factors]

def blockVariables (blocks : List (Block V)) : List (List V) :=
  blocks.map fun block => block.head :: block.tail

/-- Example 1 needs the outside-district run after the mixed first block. -/
theorem front_door_blocks :
    blockVariables (compile (fun v : Nat => v == 1 || v == 3) [0] [2] 1 3) =
      [[0, 1], [2], [3]] := by decide

theorem verma_blocks :
    blockVariables (compile (fun v : Nat => v == 0 || v == 2) [] [1, 2] 0 3) =
      [[0], [1], [2], [3]] := by decide

end
end OpenCausalScience.Papers.JungTianBareinboim2024.TianToUCA
