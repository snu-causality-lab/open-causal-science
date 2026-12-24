import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompatibleRelabeling
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RelabelCylinders

/-! Evaluate the two scaling constants as products of the requested
independent relabeling probabilities. -/

namespace CtfLean.CompatibleRelabeling

open WorldTerms DomainExtension RelabelTableLaw
open scoped BigOperators

variable {Var : Type*} {Old New : Var → Type*} {graph : Graph Var}

/-- Every componentwise inclusion of nonempty old domains admits a retraction. -/
noncomputable def extensionOfEmbedding (embedding : (x : Var) → Old x ↪ New x)
    (reference : Valuation Old) : Extension Old New := by
  classical
  let project (x : Var) (a : New x) : Old x :=
    if h : ∃ b, embedding x b = a then Classical.choose h else reference x
  refine ⟨project, fun x a => embedding x a, ?_⟩
  intro x a
  have preimage : ∃ b, embedding x b = embedding x a := ⟨a, rfl⟩
  unfold project
  rw [dite_eq_left preimage]
  exact (embedding x).injective (Classical.choose_spec preimage)

private theorem entry_eq_iff (extension : Extension Old New) (left right : Selection extension)
    (cell : TableCell Old) :
    (tableEquiv extension).symm left cell = (tableEquiv extension).symm right cell ↔
      left.pick cell.1 cell.2 = right.pick cell.1 cell.2 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

variable [Fintype Var] [∀ x, Fintype (Old x)] [∀ x, Fintype (New x)]

/-- Lifted counterfactual events use one factor for each distinct named
old variable-value pair occurring at the output of an atom. -/
theorem nameFactor_eq_product (extension : Extension Old New) (atoms : List (TermAtom Old graph)) :
    nameFactor extension (uniformLaw extension) atoms =
      (by
        classical
        exact ∏ cell ∈ Finset.univ.filter (Required atoms),
          (Fintype.card (Fiber extension cell) : ℝ)⁻¹) := by
  classical
  unfold nameFactor
  have same : (fun table => ∀ cell, Required atoms cell → KeepsName extension table cell) =
      (fun table : Selection extension => ∀ cell, Required atoms cell →
        (tableEquiv extension).symm table cell =
          (tableEquiv extension).symm (namedSelection extension) cell) := by
    funext table
    apply propext
    simp only [entry_eq_iff, KeepsName, namedSelection]
  rw [same, uniformLaw_fixed_cells]
  rfl

/-- Lifted ordinary kernels use a factor for each retained vertex, including
when external intervention values lie outside the old domain. -/
theorem kernelFactor_eq_product (extension : Extension Old New) (retained : Var → Prop)
    (row : Valuation New) :
    kernelFactor extension (uniformLaw extension) retained row =
      (by
        classical
        exact ∏ x ∈ Finset.univ.filter retained,
          (Fintype.card (Fiber extension ⟨x, extension.project x (row x)⟩) : ℝ)⁻¹) := by
  classical
  let cellOfRow (x : Var) : TableCell Old := ⟨x, extension.project x (row x)⟩
  let fixed (cell : TableCell Old) := retained cell.1 ∧ cell.2 = extension.project cell.1 (row cell.1)
  let : DecidablePred fixed := fun cell => Classical.propDecidable (fixed cell)
  let desired := rowSelection extension row
  have desired_eq (x : Var) : desired.pick x (extension.project x (row x)) = row x := by
    simp [desired, rowSelection]
  have eventsEqual :
      (fun table : Selection extension => ∀ x, retained x →
        table.pick x (extension.project x (row x)) = row x) =
      (fun table : Selection extension => ∀ cell, fixed cell →
        (tableEquiv extension).symm table cell = (tableEquiv extension).symm desired cell) := by
    funext table
    apply propext
    simp only [entry_eq_iff]
    constructor
    · rintro h ⟨x, a⟩ ⟨hx, ha⟩
      change a = extension.project x (row x) at ha
      subst a
      exact (h x hx).trans (desired_eq x).symm
    · intro h x hx
      exact (h (cellOfRow x) ⟨hx, rfl⟩).trans (desired_eq x)
  unfold kernelFactor
  rw [eventsEqual, uniformLaw_fixed_cells]
  change (∏ cell ∈ Finset.univ.filter fixed, (Fintype.card (Fiber extension cell) : ℝ)⁻¹) = _
  have image : (Finset.univ.filter retained).image cellOfRow = Finset.univ.filter fixed := by
    ext cell
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, same⟩
      refine ⟨cell.1, hx, ?_⟩
      cases cell with
      | mk x a =>
        change a = extension.project x (row x) at same
        exact congrArg (fun b : Old x => (⟨x, b⟩ : TableCell Old)) same.symm
  rw [← image, Finset.prod_image]
  intro x _ y _ same
  exact congrArg Sigma.fst same

#print axioms extensionOfEmbedding
#print axioms nameFactor_eq_product
#print axioms kernelFactor_eq_product

end CtfLean.CompatibleRelabeling
