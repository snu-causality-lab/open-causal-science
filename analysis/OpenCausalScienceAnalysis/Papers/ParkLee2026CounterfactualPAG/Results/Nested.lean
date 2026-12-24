import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutRequirements

/-! The complete nested decision in finite-world notation. The first theorem
takes an exact zero test as input. The exhaustive instance has no search
hypothesis. The accelerated instance requires the terminal search properties. -/
noncomputable section
namespace CtfLean.CutWorlds.Nested

open Mec Mec.CtfMec CutSuccess Merge Zero LabLean.Pmg
open FactorId.Conflicts LabLean.Bridge.MecCtf
open CutGeometry PAGOrdinaryBranchChecks PAGSemanticCircleBuckets
open scoped Classical
variable {n m : ℕ} {W B : Type} {X : Fin n → Type}
variable (N : Nested W X) {P : PMG n} {M0 : ADMG n} {β : Fin n → ℕ} {k : ℕ}
variable {b : Fin n → B} [Fintype W] [∀ v, Inhabited (X v)] [∀ v, Fintype (X v)]
variable [DecidableEq (Quotient (circleSetoid (diagram M0)))]

/-- A contradiction returns zero. Otherwise the common-value branch uses
the selected buckets. Only the remaining branch consults the zero test. -/
def Accepts (P : PMG n) (M0 : ADMG n) [DecidableEq (Quotient (circleSetoid (diagram M0)))]
    (F : Frame (diagram M0) b) (tests : PairTests (diagram M0)) (β : Fin n → ℕ)
    (k : ℕ) (isZero : Prop) : Prop :=
  if N.Effective ∧ N.Unique then
    if ∃ t, N.Common t then
      ∃ t choice, N.Common t ∧ N.Traversal b t choice (diagram M0) ∧
        N.Pass b t choice P M0 F tests β k
    else isZero
  else True

theorem decision (hP : IsPAG P M0) (F : Frame (diagram M0) b)
    (ord : RetainedOrder (diagram M0) Finset.univ β) (covers : ∀ w, β w < k)
    (tests : PairTests (diagram M0)) (e : N.Free ≃ Fin m)
    (isZero : Prop)
    (exactTest : SingleValue.DifferentRequired (N.past e) →
      (CutZero.Identified (N.past e) P M0 ↔ isZero)) :
    N.Identifiable M0 ↔ N.Accepts P M0 F tests β k isZero := by
  unfold Accepts
  split
  · rename_i valid
    split
    · rename_i someValue
      constructor
      · intro hid
        obtain ⟨t,one⟩ := someValue
        obtain ⟨choice,visit⟩ := N.traversal_exists b t F
        exact ⟨t,choice,one,visit,(N.pass_iff b t choice hP F ord covers tests valid.1 one visit).mp hid⟩
      · rintro ⟨t,choice,one,visit,accepted⟩
        exact (N.pass_iff b t choice hP F ord covers tests valid.1 one visit).mpr accepted
    · rename_i multi
      exact (N.past_iff e hP valid.1 valid.2).trans (exactTest (N.distinct e valid.2 multi))
  · rename_i bad
    exact iff_true_intro (N.zero_identifiable bad)

/-- No assumptions on a partial-graph search. -/
theorem all_mags (hP : IsPAG P M0) (F : Frame (diagram M0) b)
    (ord : RetainedOrder (diagram M0) Finset.univ β) (covers : ∀ w, β w < k)
    (tests : PairTests (diagram M0)) (e : N.Free ≃ Fin m) :
    N.Identifiable M0 ↔ N.Accepts P M0 F tests β k
      (∀ M, MEC M0 M → ForcedConflict (N.past e) (diagPa M)) :=
  N.decision hP F ord covers tests e _ (CutZero.identified_iff_mags hP (N.wf e))

theorem with_search (hP : IsPAG P M0) (F : Frame (diagram M0) b)
    (ord : RetainedOrder (diagram M0) Finset.univ β) (covers : ∀ w, β w < k)
    (tests : PairTests (diagram M0)) (e : N.Free ≃ Fin m)
    {T : PMG n → Prop} (search : Search (N.past e) M0 T) :
    N.Identifiable M0 ↔ N.Accepts P M0 F tests β k
      (∀ Q, T Q → ForcedConflict (N.past e) (possPa Q)) :=
  N.decision hP F ord covers tests e _ (fun d => CutZero.identified_iff_search hP (N.wf e) d search)

#print axioms decision
#print axioms all_mags
#print axioms with_search
end CtfLean.CutWorlds.Nested
