import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutUniform

/-! Manuscript statements in finite SCM semantics. -/
noncomputable section
namespace CtfLean.Graphical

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

open CutDecision
variable [DecidableEq (Quotient (circleSetoid (diagram M0)))]

/-- Theorem 1, with an order only on the retained buckets. -/
theorem factor_iff [∀ v, Fintype (X v)] {T : Finset (Fin n)}
    (hP : IsPAG P M0) (ord : RetainedOrder (diagram M0) T β)
    (covers : ∀ w ∈ T, β w < k) (tests : PairTests (diagram M0))
    (p : Fin n → ∀ v, X v) (t : ∀ v, X v) :
    MecIdentified P M0 T p t ↔
      IsWhole (bucketOf (diagram M0)) T ∧
      execute tests (bucketOf (diagram M0)) Finset.univ T = true ∧
      Check1 P T β p t ∧ ∃ v, Check2 P T β p t v k := by
  rw [mec_iff_primitive hP]
  exact theorem1_execute hP ord covers tests

/-- Consistency preprocessing. A supplied value is left untouched. -/
def replace (q : Query I B X) (raw : Plan q) : Plan q := fun i v =>
  if h : Given q v ∧ raw i v = .inl (q.want v) then
    .inr ⟨h.1.choose,h.1.choose_spec.2⟩
  else raw i v

theorem rewired (q : Query I B X) (raw : Plan q) : Rewire q raw (replace q raw) := by
  intro i v
  unfold replace
  split
  · rename_i h
    exact .inr ⟨⟨h.1.choose,h.1.choose_spec.2⟩,h.1.choose_spec.1,h.2,rfl⟩
  · exact .inl rfl

theorem reduced (q : Query I B X) (raw : Plan q) : Reduced q (replace q raw) := by
  intro i v a lit given eq
  subst a
  unfold replace at lit
  split at lit
  · cases lit
  · rename_i h
    exact h ⟨given,lit⟩

/-- Nested query after effectiveness and the one-value reduction.
The traversal records the first response at each visited bucket.
The table starts with the supplied PAST rows, before consistency rewiring. -/
theorem nested_iff [Fintype I] [∀ v, Fintype (X v)]
    (hP : IsPAG P M0) (F : Frame (diagram M0) q.bucket)
    (ord : RetainedOrder (diagram M0) (retained q) β)
    (covers : ∀ w ∈ retained q, β w < k)
    (tests : PairTests (diagram M0)) (raw : Plan q)
    {todo out : List I} {children : I → List I}
    (run : Visit q children todo [] out) (roots : ∀ i, i ∈ todo ↔ q.queried i)
    (kid : Children q (replace q raw) (possibleParent (diagram M0)) children)
    (chosen : q.pick = pick q out)
    (rows : Rows q) (prep : ∀ b, Prepared rows raw (F.adj b)) :
    Identified P M0 q raw ↔ Accept P M0 q (replace q raw) F rows.labels tests β k :=
  uniform_iff hP F ord covers tests (rewired q raw) (reduced q raw) run roots kid chosen rows prep

#print axioms factor_iff
#print axioms rewired
#print axioms reduced
#print axioms nested_iff
end CtfLean.Graphical
