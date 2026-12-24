import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutDecision

/-! Uniform identification includes singleton sets of names. We introduce
a fresh name only inside the proof of necessity. Project the symbolic
assignment back to the names occurring in the original decision. -/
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

variable [∀ v, Fintype (X v)]

def extra (X : Fin n → Type) [∀ x, Fintype (X x)] : NamedAlphabet X :=
  ⟨fun x => Option (X x),fun _ => inferInstance,fun _ => none,fun _ => some⟩

theorem extra_identified (hid : Identified P M0 q raw) :
    Identified P M0 (renameQuery (extra X) q) (renamePlan (extra X) raw) := by
  intro a inj _ _ A C ca cc pa pc same
  let e : NamedAlphabet X := ⟨a.carrier,a.finite,a.reference,fun v x => a.interpret v (some x)⟩
  have he : NamesPreserved e := fun v _ _ eq => Option.some.inj (inj v eq)
  have eq : renamePlan a (renamePlan (extra X) raw) = renamePlan e raw := by
    funext i p
    unfold renamePlan
    cases raw i p <;> rfl
  rw [eq]
  exact hid e he A C ca cc pa pc same

theorem extra_reduced (red : Reduced q s) :
    Reduced (renameQuery (extra X) q) (renamePlan (extra X) s) := by
  intro i p a h given equal
  unfold renamePlan at h
  cases e : s i p with
  | inl x =>
    rw [e] at h
    exact red i p x e given (Option.some.inj ((Sum.inl.inj h).trans equal))
  | inr j => rw [e] at h; cases h

private theorem unkind (s : Plan q) (i p) :
    Option.join (kind (renamePlan (extra X) s i p)) = kind (s i p) := by
  unfold renamePlan
  cases s i p <;> rfl

theorem extra_first (bad : First q s F.H (InvariantVisibility R)) :
    First (renameQuery (extra X) q) (renamePlan (extra X) s) F.H (InvariantVisibility R) := by
  obtain ⟨d,i,p,li,hp,inv,a,h⟩ := bad
  refine ⟨d,i,p,(rename_live _).mp li,hp,inv,some a,?_⟩
  unfold renamePlan
  rw [h]
  rfl

theorem extra_second (bad : Second q s F.H) :
    Second (renameQuery (extra X) q) (renamePlan (extra X) s) F.H := by
  obtain ⟨d,i,j,p,li,lj,eq,out,pi,pj,ne⟩ := bad
  refine ⟨d,i,j,p,(rename_live _).mp li,(rename_live _).mp lj,eq,out,pi,pj,?_⟩
  intro same
  apply ne
  exact (unkind s i p).symm.trans ((congrArg Option.join same).trans (unkind s j p))

private theorem unoutput (q : Query I B X) (p) :
    Option.join (output (renameQuery (extra X) q) p) = output q p := by
  unfold output
  have iff : Given (renameQuery (extra X) q) p ↔ Given q p := Iff.rfl
  simp only [iff]
  split <;> rfl

private theorem unlabel (s : Plan q) (x p) :
    Option.join (labels (renamePlan (extra X) s) x p) = labels s x p := by
  unfold labels
  rw [renamed_prescribed]
  cases prescribed s x p with
  | none => exact unoutput q p
  | some => rfl

theorem extra_check (check : ∃ v, Check2 P (retained q) β (labels (renamePlan (extra X) s))
    (output (renameQuery (extra X) q)) v k) :
    ∃ v, Check2 P (retained q) β (labels s) (output q) v k := by
  obtain ⟨v,two⟩ := check
  refine ⟨fun i p => Option.join (v i p),?_⟩
  intro i hi j hj
  obtain ⟨a,b⟩ := two i hi j hj
  exact ⟨(congrArg Option.join a).trans (unoutput q j),
    fun p h ext => (congrArg Option.join (b p h ext)).trans (unlabel s j p)⟩

variable [Fintype I] [DecidableEq (Quotient (circleSetoid (diagram M0)))]

set_option maxHeartbeats 2000000 in
theorem uniform_iff (hP : IsPAG P M0) (F : Frame (diagram M0) q.bucket)
    (ord : RetainedOrder (diagram M0) (retained q) β)
    (covers : ∀ w ∈ retained q, β w < k)
    (tests : PairTests (diagram M0)) (swap : Rewire q raw s) (red : Reduced q s)
    {todo out : List I} {children : I → List I}
    (run : Visit q children todo [] out) (roots : ∀ i, i ∈ todo ↔ q.queried i)
    (kid : Children q s (possibleParent (diagram M0)) children) (chosen : q.pick = pick q out)
    (rows : Rows q) (prep : ∀ b, Prepared rows raw (F.adj b)) :
    Identified P M0 q raw ↔ Accept P M0 q s F rows.labels tests β k := by
  have init := F.visitSetup run roots kid chosen
  have table := (F.table (fun b => (prep b).normal swap)).reject_iff (InvariantVisibility (diagram M0))
  constructor
  · intro hid
    let : ∀ v, Nontrivial ((extra X).carrier v) :=
      fun v => ⟨none,some (q.want v),fun h => Option.some_ne_none _ h.symm⟩
    have deny : ¬ Witness (diagram M0) (renameQuery (extra X) q) (renamePlan (extra X) s) :=
      fun w => not_identified hP (rename_rewire _ swap) w (extra_identified hid)
    have pass : ¬ Failed q s F.H (InvariantVisibility (diagram M0)) := by
      intro failed
      rcases init.failed_iff.mp failed with l | r
      · exact deny (first_witness (q := renameQuery (extra X) q) (F := F) (extra_reduced red) (extra_first (F := F) l))
      · exact deny (second_witness (q := renameQuery (extra X) q) (F := F) (extra_reduced red) (extra_second (F := F) r))
    refine ⟨fun h => pass (table.mp h),?_,circle_automatic P s F ord,?_⟩
    · by_contra h
      exact not_identified hP swap (CutTerms.execute_failure F init pass tests (Bool.eq_false_iff.mpr h)) hid
    · apply extra_check
      by_contra h
      exact deny (failed_prefix_witness (q := renameQuery (extra X) q) hP F ord
        (fun d => rename_success _ (init.success pass d)) h)
  · rintro ⟨pass,ordinary,_,two⟩
    have whole := CutTerms.retained_whole (q := q) F.buckets
    have kernel := Ordinary.kernel_of_execution F.valid tests whole ordinary
    exact identified hP F ord covers (init.success (fun h => pass (table.mpr h))) swap
      ((mec_kernel_iff hP).mpr kernel) two

#print axioms extra_identified
#print axioms extra_reduced
#print axioms extra_first
#print axioms extra_second
#print axioms extra_check
#print axioms uniform_iff
end CtfLean.CutDecision
