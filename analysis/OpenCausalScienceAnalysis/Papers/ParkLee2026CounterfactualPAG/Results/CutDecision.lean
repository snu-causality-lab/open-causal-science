import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutOrdinary
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutInput
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutVisit
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutLabels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutCover
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutSubstitute
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.RetainedIff
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.MecIff

/-! Decision equivalence at the input of CUT-REDUCE.
Both directions use the same observational equivalence on finite SCMs. -/
noncomputable section
namespace CtfLean.CutDecision

open Mec Mec.CtfMec Mec.CtfMec.FactorId Mec.CtfMec.CutSuccess LabLean.Bridge.MecCtf
open Mec.CtfMec.FactorId.Assignment Mec.CtfMec.FactorId.Conflicts
open ModelBridge CutGeometry CutModels CutPrefix
open CutDetection CutTables CutCompressed CutLabels CutVisit
open CutTerms (parents parent_mem Reduced Witness)
open PAGSemanticCircleBuckets PAGOrdinaryBoundaryRemoval
open PAGOrdinaryBranchChecks PAGOrdinaryIDPExecution
open PAGRootedCompletion PAGVisibleColliderTransfer PAGStandardAugmentation
open BowDownward UniformEvidenceReduction
open scoped Classical
variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {s raw : Plan q} {P : PMG n} {M0 : ADMG n}
variable {R : Diagram (Fin n)} {F : Frame R q.bucket} {β : Fin n → ℕ} {k : ℕ}

theorem rename_live (a : NamedAlphabet X) {H : Parents n} {i : I} :
    Live q s H i ↔ Live (renameQuery a q) (renamePlan a s) H i := by
  constructor
  · intro h
    induction h with
    | root r => exact .root r
    | supply j _ edge val ih =>
      exact Live.supply (q := renameQuery a q) j ih edge (by unfold renamePlan; rw [val]; rfl)
  · intro h
    induction h with
    | root r => exact .root r
    | @supply k v j _ edge val ih =>
      apply Live.supply (q := q) j ih edge
      unfold renamePlan at val
      cases h : s k v with
      | inl x => rw [h] at val; cases val
      | inr z =>
        rw [h] at val
        exact congrArg Sum.inr (Sum.inr.inj val)

theorem rename_success (a : NamedAlphabet X) {H : Parents n} (ok : Success q s H) :
    Success (renameQuery a q) (renamePlan a s) H := by
  have map (i v) : kind (renamePlan a s i v) = (kind (s i v)).map (a.interpret v) := by
    unfold renamePlan
    cases s i v <;> rfl
  refine ⟨ok.start,ok.owner_pick,fun b r h => (rename_live a).mp (ok.live_pick b r h),
    ?_,ok.common,?_,?_⟩
  · intro b r pick v par out absent
    rw [map,Option.map_eq_none_iff] at absent
    exact ok.visit b r pick v par out absent
  · intro i live v par same
    rw [map,ok.inside i ((rename_live a).mpr live) v par same]
    rfl
  · intro i j li lj same v par out
    rw [map,map,ok.outside i j ((rename_live a).mpr li) ((rename_live a).mpr lj) same v par out]

theorem expansion (hP : IsPAG P M0) (F : Frame (diagram M0) q.bucket)
    (pass : ∀ d, Success q s (F.H d)) (swap : Rewire q raw s)
    (a : NamedAlphabet X) [∀ v, Inhabited (a.carrier v)] [∀ v, DecidableEq (a.carrier v)]
    (A : Packed a.carrier) (compat : A.scm.toMech.CompatPAG M0) :
    prob A (renamePlan a raw) =
      ∑ b : Index (renameQuery a q),
        ctfQ A.scm P (row (renamePlan a s) (assemble (renameQuery a q) b))
          (assemble (renameQuery a q) b) (retained q) := by
  obtain ⟨d,covers⟩ := F.cover (A.member hP compat)
  have sub (v) : A.scm.toMech.pa v ⊆ F.H d v := by
    intro u hu
    apply covers v
    exact (parent_mem _).mpr (A.scm.toMech.diag_dir.mpr hu)
  exact (rename_success a (pass d)).probability (rename_rewire a swap) hP A.scm compat sub

set_option maxHeartbeats 1200000 in
theorem identified (hP : IsPAG P M0) (F : Frame (diagram M0) q.bucket)
    (ord : RetainedOrder (diagram M0) (retained q) β)
    (covers : ∀ w ∈ retained q, β w < k)
    (pass : ∀ d, Success q s (F.H d)) (swap : Rewire q raw s)
    (kernel : MecKernelIdentified M0 (retained q))
    (check : ∃ v, Check2 P (retained q) β (labels s) (output q) v k) :
    Identified P M0 q raw := by
  obtain ⟨v,two⟩ := check
  intro a _ _ _ A C ca cc pa pc obs
  rw [expansion hP F pass swap a A ca,expansion hP F pass swap a C cc]
  have same := kernel a.carrier A C ca cc pa pc obs
  obtain ⟨d⟩ := F.seed
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨one,checks⟩ := assembled_checks a F ord (pass d) two b
  exact Retained.identified_from_kernel hP A.scm C.scm ca cc pa pc same ord covers one checks

variable [Fintype I] [∀ v, Fintype (X v)] [∀ v, Nontrivial (X v)]
variable [DecidableEq (Quotient (circleSetoid (diagram M0)))]

/-- The free labels remain symbolic throughout the two row checks. -/
def Accept (P : PMG n) (M0 : ADMG n)
    [DecidableEq (Quotient (circleSetoid (diagram M0)))] (q : Query I B X) (s : Plan q)
    (F : Frame (diagram M0) q.bucket) (L : Labels I n)
    (tests : PairTests (diagram M0)) (β : Fin n → ℕ) (k : ℕ) : Prop :=
  ¬ Reject q s F.H F.adj L F.rev (InvariantVisibility (diagram M0)) ∧
  execute tests (bucketOf (diagram M0)) Finset.univ (retained q) = true ∧
  Check1 P (retained q) β (labels s) (output q) ∧
  ∃ v, Check2 P (retained q) β (labels s) (output q) v k

set_option maxHeartbeats 1800000 in
theorem complete (hP : IsPAG P M0) (F : Frame (diagram M0) q.bucket)
    (ord : RetainedOrder (diagram M0) (retained q) β)
    (covers : ∀ w ∈ retained q, β w < k)
    (tests : PairTests (diagram M0)) (swap : Rewire q raw s) (red : Reduced q s)
    (init : Setup q s F.H (InvariantVisibility (diagram M0)))
    {L : Labels I n} (norm : ∀ b, Normal q s (F.adj b) L) :
    Identified P M0 q raw ↔ Accept P M0 q s F L tests β k := by
  have table := (F.table norm).reject_iff (InvariantVisibility (diagram M0))
  constructor
  · intro hid
    have deny : ¬ Witness (diagram M0) q s := fun w => not_identified hP swap w hid
    have pass := fun h => deny (rejection red init h)
    refine ⟨fun h => pass (table.mp h),?_,circle_automatic P s F ord,?_⟩
    · by_contra h
      exact deny (CutTerms.execute_failure F init pass tests (Bool.eq_false_iff.mpr h))
    · by_contra h
      exact deny (failed_prefix_witness hP F ord (init.success pass) h)
  · rintro ⟨pass,ordinary,_,two⟩
    have whole := CutTerms.retained_whole (q := q) F.buckets
    have kernel := Ordinary.kernel_of_execution F.valid tests whole ordinary
    exact identified hP F ord covers (init.success (fun h => pass (table.mpr h))) swap
      ((mec_kernel_iff hP).mpr kernel) two

theorem prepared_iff (hP : IsPAG P M0) (F : Frame (diagram M0) q.bucket)
    (ord : RetainedOrder (diagram M0) (retained q) β)
    (covers : ∀ w ∈ retained q, β w < k)
    (tests : PairTests (diagram M0)) (swap : Rewire q raw s) (red : Reduced q s)
    {todo out : List I} {children : I → List I}
    (run : Visit q children todo [] out) (roots : ∀ i, i ∈ todo ↔ q.queried i)
    (kid : Children q s (possibleParent (diagram M0)) children) (chosen : q.pick = pick q out)
    (rows : Rows q) (prep : ∀ b, Prepared rows raw (F.adj b)) :
    Identified P M0 q raw ↔ Accept P M0 q s F rows.labels tests β k :=
  complete hP F ord covers tests swap red (F.visitSetup run roots kid chosen)
    (fun b => (prep b).normal swap)

#print axioms rename_live
#print axioms rename_success
#print axioms expansion
#print axioms identified
#print axioms complete
#print axioms prepared_iff
end CtfLean.CutDecision
