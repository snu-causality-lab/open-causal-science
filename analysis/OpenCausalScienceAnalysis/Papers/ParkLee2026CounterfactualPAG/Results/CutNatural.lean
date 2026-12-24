import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutWorlds
/-! Endpoints of the nested decision on a finite collection of worlds. -/
noncomputable section
namespace CtfLean.CutWorlds.Nested

open Mec Mec.CtfMec CutSuccess CutModels CutLabels CutVisit
open UniformEvidenceReduction BowDownward LabLean.Bridge.MecCtf
open FactorId FactorId.ModelBridge FactorId.Conflicts
open CutGeometry PAGRootedCompletion PAGOrdinaryBranchChecks PAGSemanticCircleBuckets
open Graphical CutDecision
open scoped Classical

variable {n : ℕ} {W B : Type} {X : Fin n → Type}
variable (N : Nested W X) (b : Fin n → B) (want : Values X) (pick : B → Option N.Free)
variable {P : PMG n} {M0 : ADMG n} {β : Fin n → ℕ} {k : ℕ}

def mass (a : NamedAlphabet X) (A : Packed a.carrier) :=
  @SCM.P _ _ _ _ _ _ _ A.scm (N.event a A.scm.toMech) (Classical.decPred _)

def Identifiable (M0 : ADMG n) : Prop :=
  ∀ (a : NamedAlphabet X), NamesPreserved a →
    ∀ [∀ i, Inhabited (a.carrier i)] [∀ i, DecidableEq (a.carrier i)] (A C : Packed a.carrier),
    A.scm.toMech.CompatPAG M0 → C.scm.toMech.CompatPAG M0 →
    (∀ v, 0 < A.scm.Q Finset.univ v) → (∀ v, 0 < C.scm.Q Finset.univ v) →
    A.scm.Q Finset.univ = C.scm.Q Finset.univ → N.mass a A = N.mass a C

def Unique : Prop := ∀ i x y, N.demand i x → N.demand i y → x = y

variable [∀ v, Inhabited (X v)]

theorem necessary (a : NamedAlphabet X) (inj : NamesPreserved a)
    {L : Type} {U : L → Type} {M : Mech n a.carrier L U} {u : ∀ l, U l}
    (occurs : N.event a M u) : N.Effective ∧ N.Unique := by
  obtain ⟨t,sol,req⟩ := occurs
  let deflt : Values X := fun _ => default
  have val (i : N.Free) (x) (h : N.demand i x) : t i.val.1 i.val.2 = a.interpret _ x := by
    obtain ⟨w,asked,read⟩ := h
    have eq := N.from_scene (fun _ => ()) deflt (fun _ => none) a M u t sol w i.val.2
    unfold scene at eq
    rw [read] at eq
    exact eq.trans (req _ _ _ asked)
  constructor
  · intro w v x y asked read
    have eq := N.from_scene (fun _ => ()) deflt (fun _ => none) a M u t sol w v
    unfold scene at eq
    rw [read] at eq
    exact inj v (eq.trans (req _ _ _ asked))
  · exact fun i x y hx hy => inj _ ((val i x hx).symm.trans (val i y hy))

theorem zero (bad : ¬ (N.Effective ∧ N.Unique)) (a : NamedAlphabet X)
    (inj : NamesPreserved a) (A : Packed a.carrier) : N.mass a A = 0 := by
  unfold mass SCM.P
  exact Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => bad (N.necessary a inj h))

theorem zero_identifiable (bad : ¬ (N.Effective ∧ N.Unique)) :
    N.Identifiable M0 := by
  intro a inj _ _ A C _ _ _ _ _
  exact (N.zero bad a inj A).trans (N.zero bad a inj C).symm

omit [∀ v, Inhabited (X v)] in
theorem common_mass (consistent : N.Effective) (one : N.Common want)
    (a : NamedAlphabet X) (A : Packed a.carrier) :
    N.mass a A = prob A (renamePlan a (N.raw b want pick)) := by
  unfold mass prob SCM.P
  refine Finset.sum_congr rfl ?_
  intro u _
  simp only [N.event_iff b want pick a A.scm.toMech u consistent one]

omit [∀ v, Inhabited (X v)] in
theorem common_iff (consistent : N.Effective) (one : N.Common want) :
    N.Identifiable M0 ↔ CutModels.Identified P M0 (N.query b want pick) (N.raw b want pick) := by
  constructor
  · intro h a inj _ _ A C ca cc pa pc obs
    exact (N.common_mass b want pick consistent one a A).symm.trans
      ((h a inj A C ca cc pa pc obs).trans (N.common_mass b want pick consistent one a C))
  · intro h a inj _ _ A C ca cc pa pc obs
    exact (N.common_mass b want pick consistent one a A).trans
      ((h a inj A C ca cc pa pc obs).trans (N.common_mass b want pick consistent one a C).symm)

def Traversal (R : Diagram (Fin n)) : Prop :=
  let q := N.query b want pick
  ∃ todo children out, Visit q children todo [] out ∧
    (∀ i, i ∈ todo ↔ q.queried i) ∧
    Children q (Graphical.replace q (N.raw b want pick)) (possibleParent R) children ∧
    q.pick = CutVisit.pick q out

variable [Fintype W]

omit [∀ v, Inhabited (X v)] in
theorem traversal_exists {R : Diagram (Fin n)} (F : Frame R b) :
    ∃ choice, N.Traversal b want choice R := by
  let q := N.query b want (fun _ => none)
  let raw := N.raw b want (fun _ => none)
  obtain ⟨todo,children,out,roots,kid,run,_⟩ :=
    Frame.firstVisit_exists (q := q) F (Graphical.replace q raw)
  let choice := CutVisit.pick q out
  let q' := N.query b want choice
  have transport {a d z} (v : Visit q children a d z) : Visit q' children a d z := by
    induction v with
    | stop => exact .stop
    | skip h _ ih => exact .skip h ih
    | take h _ ih => exact .take h ih
  exact ⟨choice,todo,children,out,transport run,roots,kid,rfl⟩

variable [∀ v, Fintype (X v)] [DecidableEq (Quotient (circleSetoid (diagram M0)))]

def Pass (P : PMG n) (M0 : ADMG n) [DecidableEq (Quotient (circleSetoid (diagram M0)))]
    (F : Frame (diagram M0) b) (tests : PairTests (diagram M0)) (β : Fin n → ℕ) (k : ℕ) : Prop :=
  let q := N.query b want pick
  Accept P M0 q (Graphical.replace q (N.raw b want pick)) F (N.rows b want pick).labels tests β k

omit [∀ v, Inhabited (X v)] in
theorem pass_iff (hP : IsPAG P M0) (F : Frame (diagram M0) b)
    (ord : RetainedOrder (diagram M0) Finset.univ β) (covers : ∀ w, β w < k)
    (tests : PairTests (diagram M0)) (consistent : N.Effective) (one : N.Common want)
    (visit : N.Traversal b want pick (diagram M0)) :
    N.Identifiable M0 ↔ N.Pass b want pick P M0 F tests β k := by
  obtain ⟨todo,children,out,run,roots,kid,chosen⟩ := visit
  have order : RetainedOrder (diagram M0) (retained (N.query b want pick)) β :=
    ⟨fun x y _ _ => ord.buckets x y (Finset.mem_univ _) (Finset.mem_univ _),
      fun x y _ _ => ord.before x y (Finset.mem_univ _) (Finset.mem_univ _)⟩
  exact (N.common_iff b want pick (P := P) consistent one).trans
    (nested_iff (q := N.query b want pick) hP F order (fun w _ => covers w) tests (N.raw b want pick)
      run roots kid chosen (N.rows b want pick) (fun _ => N.prepared b want pick _))

#print axioms necessary
#print axioms zero_identifiable
#print axioms common_iff
#print axioms traversal_exists
#print axioms pass_iff
end CtfLean.CutWorlds.Nested
