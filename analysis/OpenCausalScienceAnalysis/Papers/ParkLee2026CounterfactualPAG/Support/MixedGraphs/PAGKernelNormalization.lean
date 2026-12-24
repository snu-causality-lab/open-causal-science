import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGDirectToPositiveModel
import Mathlib.Data.Fintype.Pi

/-! Hard intervention kernels are ordinary normalized probability
kernels on their retained coordinates with exactly the permitted inputs. -/

namespace CtfLean.PAGKernelNormalization

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization FiniteEventSums
open BowDownward LatentProjection CoveredActualObservationModels EvidencePAGRootAdapter
open PAGDirectToPositiveModel ScopedPositiveCumulants
open scoped BigOperators

variable {V : Type} {Value : V → Type} {graph : Graph V} {State : Type}
variable [∀ v, Fintype (Value v)]

noncomputable def replaceRetained (retained : Finset V) (fixed : Valuation Value)
    (values : (v : ↥retained) → Value v.val) : Valuation Value := by
  classical
  exact fun v => if present : v ∈ retained then values ⟨v, present⟩ else fixed v

/-- This formula sums only over the retained coordinates, holding all
fixed inputs constant. -/
def normalizedKernel (retained : Finset V) (p : Valuation Value → ℝ) : Prop := by
  classical
  exact ∀ fixed, ∑ values : (v : ↥retained) → Value v.val, p (replaceRetained retained fixed values) = 1

def respectsInputs (diagram : Diagram V) (retained : Finset V) (p : Valuation Value → ℝ) : Prop :=
  ∀ row other, (∀ x ∈ retained, row x = other x) →
    (∀ p, p ∉ retained → (∃ y ∈ retained, diagram.directed p y) → row p = other p) → p row = p other

omit [(v : V) → Fintype (Value v)] in
theorem model_kernel_respects_inputs (diagram : Diagram V) (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (model : Model Value State graph) (law : FiniteLaw State ℝ) (retained : Finset V) :
    respectsInputs diagram retained (kernelMass model law (fun x => x ∈ retained)) := by
  intro row other agreeOn agreeParents
  apply kernelMass_eq_of_equal_retained_and_external_rows model law _ row other agreeOn
  intro p notIn parent
  obtain ⟨x, hx, edge⟩ := parent
  exact agreeParents p notIn ⟨x, hx, (parents p x).mp edge⟩

theorem model_kernel_normalized (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (retained : Finset V) : normalizedKernel retained (kernelMass model law (fun x => x ∈ retained)) := by
  classical
  intro fixed
  let Rows := (v : ↥retained) → Value v.val
  let clamp : HardIntervention Value := fun v => if v ∈ retained then none else some (fixed v)
  let output (state : State) : Rows := fun v => runHard model state clamp v.val
  let piece (values : Rows) (state : State) : Prop := output state = values
  have recovers (labels : Rows) : kernelMass model law (fun x => x ∈ retained)
      (replaceRetained retained fixed labels) = mass law (piece labels) := by
    unfold kernelMass
    exact @eventMass_eq_of_equivalence State ℝ _ _ _ _ law _ _
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) (fun state => by
      have clamps (decideRetained : DecidablePred (fun x => x ∈ retained)) :
          @clampOutside V Value (fun x => x ∈ retained) decideRetained
            (replaceRetained retained fixed labels) = clamp := by
        funext x
        by_cases present : x ∈ retained
        · simp only [clampOutside, clamp, ite_eq_left present]
        · simp only [clampOutside, clamp, ite_eq_right present, replaceRetained, dite_eq_right present]
      rw [clamps]
      constructor
      · intro fits
        funext x
        have matched := fits x.val x.property
        simpa only [replaceRetained, dite_eq_left x.property] using matched
      · intro fits x kept
        have matched := congrFun fits ⟨x, kept⟩
        simpa only [replaceRetained, dite_eq_left kept] using matched)
  have split := probability_eq_sum_of_disjoint (finiteProbability law) (Finset.univ : Finset Rows).toList
    (fun _ => True) piece (Finset.nodup_toList _) (by
      intro state
      exact ⟨fun _ => ⟨output state, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, fun _ => trivial⟩)
    (fun _ _ _ _ _ left right => left.symm.trans right)
  rw [(finiteProbability law).total, Finset.sum_map_toList] at split
  change (∑ labels : Rows, kernelMass model law _ (replaceRetained retained fixed labels)) = 1
  simp only [recovers]
  exact split.symm

#print axioms model_kernel_respects_inputs
#print axioms model_kernel_normalized

end CtfLean.PAGKernelNormalization
