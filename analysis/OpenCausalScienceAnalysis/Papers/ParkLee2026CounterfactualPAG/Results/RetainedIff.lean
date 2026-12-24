import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.ModelBridge
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Retained

/-!
# Theorem 1 for an order of the retained buckets

Only possible parents inside T constrain the ordering. The values
assigned outside T do not have to extend it to a topological order.
-/

namespace Mec.CtfMec.FactorId.ModelBridge

open Mec LabLean.Bridge.MecCtf
open CtfLean CtfLean.Ordinary CtfLean.WorldTerms
open CtfLean.PAGSemanticCircleBuckets CtfLean.PAGOrdinaryBoundaryRemoval
open CtfLean.PAGOrdinaryBranchChecks CtfLean.PAGOrdinaryIDPExecution
open CtfLean.PAGUnnestedPrefixContexts CtfLean.PAGStandardAugmentation
open Mec.CtfMec.FactorId.Assignment

variable {n : ℕ} {P : PMG n} {M0 : ADMG n}
variable {Name : Fin n → Type} {T : Finset (Fin n)} {p : Fin n → Valuation Name}
variable {t : Valuation Name} {v : ℕ → Valuation Name} {k : ℕ} {β : Fin n → ℕ}

set_option maxHeartbeats 1200000 in
/-- Sufficiency for the same independent-root predicate as necessity.
Both models realize the named labels in the same finite alphabet. -/
theorem primitive_of_retained_checks (hP : IsPAG P M0) (identified : KernelIdentified (diagram M0) T)
    (order : Conflicts.RetainedOrder (diagram M0) T β)
    (covers : ∀ w ∈ T, β w < k)
    (one : Check1 P T β p t) (two : Check2 P T β p t v k) :
    PrimitiveIdentified (diagram M0) T p t := by
  classical
  intro a _ left right bid bid' inL inR mL mR rootsL rootsR observed
  obtain ⟨r⟩ := rootsL
  obtain ⟨s⟩ := rootsR
  let _ : ∀ i, Inhabited (a.carrier i) := fun i => ⟨a.reference i⟩
  have agree : (pack r).scm.Q T = (pack s).scm.Q T :=
    (kernel_eq r T).trans ((identified a.carrier left right bid bid' inL inR mL mR observed).trans
      (kernel_eq s T).symm)
  rw [← factor_eq a r hP inL, ← factor_eq a s hP inR]
  refine Retained.identified_from_kernel hP (pack r).scm (pack s).scm
    (pack_compatible r hP inL) (pack_compatible s hP inR)
    (observation_pos r) (observation_pos s) agree order (v := fun i j => a.interpret j (v i j))
    covers ?_ ?_
  · intro j hj x hx level edge
    exact congrArg (a.interpret x) (one j hj x hx level edge)
  · intro i hi j hj
    obtain ⟨out, args⟩ := two i hi j hj
    exact ⟨congrArg (a.interpret j) out,
      fun w edge external => congrArg (a.interpret w) (args w edge external)⟩

variable [∀ i, Fintype (Name i)]

/-- Theorem 1 with ordinary kernel identification as the first test. -/
theorem theorem1_retained (hP : IsPAG P M0)
    (order : Conflicts.RetainedOrder (diagram M0) T β)
    (covers : ∀ w ∈ T, β w < k) :
    PrimitiveIdentified (diagram M0) T p t ↔
      KernelIdentified (diagram M0) T ∧ Check1 P T β p t ∧
      ∃ vals, Check2 P T β p t vals k := by
  classical
  refine ⟨fun hid => ?_, ?_⟩
  · exact (Conflicts.retained_order_necessity hP order hid (semanticTests _) k).2.2
  · rintro ⟨ordinary, one, vals, two⟩
    exact primitive_of_retained_checks hP ordinary order covers one two

/-- The same equivalence with the ordinary call replaced by the actual
Boolean execution of the exact graph tests. -/
theorem theorem1_execute [DecidableEq (Quotient (circleSetoid (diagram M0)))]
    (hP : IsPAG P M0) (order : Conflicts.RetainedOrder (diagram M0) T β)
    (covers : ∀ w ∈ T, β w < k) (tests : PairTests (diagram M0)) :
    PrimitiveIdentified (diagram M0) T p t ↔
      IsWhole (bucketOf (diagram M0)) T ∧
      execute tests (bucketOf (diagram M0)) Finset.univ T = true ∧
      Check1 P T β p t ∧ ∃ vals, Check2 P T β p t vals k := by
  constructor
  · intro hid
    obtain ⟨whole, passed, _, checks⟩ := Conflicts.retained_order_necessity hP order hid tests k
    exact ⟨whole, passed, checks⟩
  · rintro ⟨whole, passed, one, vals, two⟩
    have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
    exact primitive_of_retained_checks hP (kernel_of_execution valid tests whole passed)
      order covers one two

#print axioms primitive_of_retained_checks
#print axioms theorem1_retained
#print axioms theorem1_execute

end Mec.CtfMec.FactorId.ModelBridge
