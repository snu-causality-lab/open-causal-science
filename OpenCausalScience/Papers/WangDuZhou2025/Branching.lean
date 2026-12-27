module
public import OpenCausalScience.Discovery.OrientationClosure

/-! # Binary branches of MAG listing

Wang, Du and Zhou (2025), Algorithm 1 and the proof of Theorem 2.
A circle is split into its tail and arrowhead branches. Sound mark
refinements preserve each branch's admissible completions. The proof
assumes that the fully oriented leaves are admissible; graph-level local
completeness must establish that property for the generated tree.

Source: https://proceedings.mlr.press/v267/wang25y.html
-/

namespace OpenCausalScience.Papers.WangDuZhou2025.Branching

open OpenCausalScience.Discovery.OrientationClosure

@[expose] public section

variable {Endpoint : Type} [DecidableEq Endpoint]

def assign (before : PartialMarks Endpoint) (e : Endpoint) (b : Bool) :
    PartialMarks Endpoint :=
  fun f => if f = e then some b else before f

theorem matches_assign_iff {before : PartialMarks Endpoint} {g : Marks Endpoint}
    {e : Endpoint} {b : Bool} (circle : before e = none) :
    Matches (assign before e b) g ↔ Matches before g ∧ g e = b := by
  constructor
  · intro h
    exact ⟨fun f bit mark => by
      by_cases same : f = e
      · subst f
        simp [circle] at mark
      · exact h f bit (by simpa [assign, same] using mark),
      h e b (by simp [assign])⟩
  · rintro ⟨h, gMark⟩ f bit mark
    by_cases same : f = e
    · subst f
      have equal : b = bit := by simpa [assign] using mark
      exact gMark.trans equal
    · exact h f bit (by simpa [assign, same] using mark)

def completeMarks (p : PartialMarks Endpoint) : Marks Endpoint :=
  fun e => (p e).getD false

omit [DecidableEq Endpoint] in
private theorem matches_total_iff {p : PartialMarks Endpoint} {g : Marks Endpoint}
    (total : ∀ e, (p e).isSome = true) : Matches p g ↔ g = completeMarks p := by
  constructor
  · intro h
    funext e
    obtain ⟨b, hMark⟩ := Option.isSome_iff_exists.mp (total e)
    simpa [completeMarks, hMark] using h e b hMark
  · rintro rfl e b hMark
    simp [completeMarks, hMark]

inductive BranchTree (Endpoint : Type) where
  | leaf (g : Marks Endpoint) : BranchTree Endpoint
  | branch (tail arrow : BranchTree Endpoint) : BranchTree Endpoint

def BranchTree.leaves : BranchTree Endpoint → List (Marks Endpoint)
  | .leaf g => [g]
  | .branch tail arrow => tail.leaves ++ arrow.leaves

/-- The nested listing loops can be viewed as one binary tree. Each
child first fixes the selected circle and then applies sound orientation
updates; a leaf must be fully marked and admissible. -/
inductive ValidTree (admissible : Marks Endpoint → Prop) :
    PartialMarks Endpoint → BranchTree Endpoint → Prop where
  | leaf {p : PartialMarks Endpoint} (total : ∀ e, (p e).isSome = true)
      (valid : admissible (completeMarks p)) :
      ValidTree admissible p (.leaf (completeMarks p))
  | branch {p tail arrow : PartialMarks Endpoint} {e : Endpoint}
      {tailTree arrowTree : BranchTree Endpoint} (circle : p e = none)
      (tailRefines : SoundRun admissible (assign p e false) tail)
      (arrowRefines : SoundRun admissible (assign p e true) arrow)
      (tailValid : ValidTree admissible tail tailTree)
      (arrowValid : ValidTree admissible arrow arrowTree) :
      ValidTree admissible p (.branch tailTree arrowTree)

/-- Every valid completion occurs among the leaves and all leaves
are valid compatible completions. -/
theorem ValidTree.mem_leaves_iff {admissible : Marks Endpoint → Prop}
    {p : PartialMarks Endpoint} {tree : BranchTree Endpoint}
    (proof : ValidTree admissible p tree) (g : Marks Endpoint) :
    g ∈ tree.leaves ↔ admissible g ∧ Matches p g := by
  induction proof with
  | leaf total valid =>
      simp only [BranchTree.leaves, List.mem_singleton, matches_total_iff total]
      exact ⟨fun h => ⟨h.symm ▸ valid, h⟩, And.right⟩
  | @branch p tail arrow e tailTree arrowTree circle tailRefines arrowRefines
      tailValid arrowValid tailIH arrowIH =>
      simp only [BranchTree.leaves, List.mem_append, tailIH, arrowIH]
      constructor
      · rintro (⟨valid, tailMatch⟩ | ⟨valid, arrowMatch⟩)
        · exact ⟨valid, (matches_assign_iff circle).mp
            ((tailRefines.matches_iff valid).mp tailMatch) |>.1⟩
        · exact ⟨valid, (matches_assign_iff circle).mp
            ((arrowRefines.matches_iff valid).mp arrowMatch) |>.1⟩
      · rintro ⟨valid, h⟩
        cases mark : g e with
        | false => exact .inl ⟨valid, (tailRefines.matches_iff valid).mpr
            ((matches_assign_iff circle).mpr ⟨h, mark⟩)⟩
        | true => exact .inr ⟨valid, (arrowRefines.matches_iff valid).mpr
            ((matches_assign_iff circle).mpr ⟨h, mark⟩)⟩

/-- Distinct leaves split at an endpoint on which they disagree. -/
theorem ValidTree.nodup_leaves {admissible : Marks Endpoint → Prop}
    {p : PartialMarks Endpoint} {tree : BranchTree Endpoint}
    (proof : ValidTree admissible p tree) : tree.leaves.Nodup := by
  induction proof with
  | leaf => simp [BranchTree.leaves]
  | @branch p tail arrow e tailTree arrowTree circle tailRefines arrowRefines
      tailValid arrowValid tailIH arrowIH =>
      simp only [BranchTree.leaves, List.nodup_append]
      refine ⟨tailIH, arrowIH, ?_⟩
      intro g gMem h hMem equal
      subst h
      obtain ⟨valid, tailMatch⟩ := tailValid.mem_leaves_iff g |>.mp gMem
      have arrowMatch := (arrowValid.mem_leaves_iff g |>.mp hMem).2
      have tailMark := ((matches_assign_iff circle).mp
        ((tailRefines.matches_iff valid).mp tailMatch)).2
      have arrowMark := ((matches_assign_iff circle).mp
        ((arrowRefines.matches_iff valid).mp arrowMatch)).2
      simp [tailMark] at arrowMark

end
end OpenCausalScience.Papers.WangDuZhou2025.Branching
