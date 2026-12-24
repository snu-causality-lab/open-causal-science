import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutNatural
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutIndexed
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutZero

/-! Translate the requirements of nested worlds to one PAST record per
free coordinate. Each requirement first follows all interventions on its
own coordinate. A literal either satisfies or contradicts that request. -/
noncomputable section
namespace CtfLean.CutWorlds.Nested

open Mec Mec.CtfMec CutSuccess CutModels CutPast Merge Zero
open FactorId.ModelBridge UniformEvidenceReduction
open scoped Classical
variable {n m : ℕ} {W : Type} {X : Fin n → Type}
variable (N : Nested W X) {P : PMG n} {M0 : ADMG n}

def requested (i : N.Free) : Option (X i.val.2) :=
  if h : ∃ x, N.demand i x then some h.choose else none

theorem requested_iff (ok : N.Unique) (i : N.Free) (x) :
    N.requested i = some x ↔ N.demand i x := by
  unfold requested
  split
  · rename_i h
    constructor
    · intro e
      exact Option.some.inj e ▸ h.choose_spec
    · exact fun d => congrArg some (ok _ _ _ h.choose_spec d)
  · rename_i h
    exact ⟨(fun e => by cases e),fun d => (h ⟨x,d⟩).elim⟩

variable [∀ v, Inhabited (X v)]

def base := N.query (fun _ => ()) (fun _ => default) (fun _ => none)
def plan0 : Plan N.base := N.raw (fun _ => ()) (fun _ => default) (fun _ => none)
def past (e : N.Free ≃ Fin m) := indexed N.base N.plan0 e N.requested

theorem wf (e : N.Free ≃ Fin m) : (N.past e).WellFormed :=
  indexed_wellFormed N.plan0 e N.requested

theorem distinct (e : N.Free ≃ Fin m) (ok : N.Unique) (multi : ¬ ∃ t, N.Common t) :
    SingleValue.DifferentRequired (N.past e) := by
  by_contra same
  obtain ⟨t,adm⟩ := SingleValue.single_iff_exists.mp same
  apply multi
  refine ⟨t,?_⟩
  intro i x d
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  exact (adm j x ((N.requested_iff ok _ _).mpr d)).symm

variable (a : NamedAlphabet X) {L : Type} {U : L → Type}
    (M : Mech n a.carrier L U) (u : ∀ l, U l)

def reqs (i : N.Free) := (N.requested i).map (a.interpret i.val.2)

theorem required_iff (valid : N.Effective) (ok : N.Unique) :
    N.event a M u ↔ required (renamePlan a N.plan0) (N.reqs a) M u := by
  let b := fun _ : Fin n => ()
  let want : Values X := fun _ => default
  let pick := fun _ : Unit => (none : Option N.Free)
  constructor
  · rintro ⟨t,sol,req⟩
    let r : N.ResponsesAt b want pick a := fun i => t i.val.1 i.val.2
    refine ⟨r,?_,?_⟩
    · intro i
      have eq : N.scene b want pick a r i.val.1 = t i.val.1 :=
        funext fun v => N.from_scene b want pick a M u t sol i.val.1 v
      change M.f i.val.2 (N.scene b want pick a r i.val.1) u = t i.val.1 i.val.2
      rw [eq]
      have h := sol i.val.1 i.val.2
      rw [i.property] at h
      exact h.symm
    · intro i y h
      obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w,hw,read⟩ := (N.requested_iff ok i x).mp hx
      have v := N.from_scene b want pick a M u t sol w i.val.2
      unfold scene at v
      rw [read] at v
      exact v.trans ((req _ _ _ hw).trans eq)
  · rintro ⟨r,sol,req⟩
    refine ⟨_,N.to_scene b want pick a M u r sol,?_⟩
    intro w v x hx
    unfold scene
    cases h : N.resolve w v with
    | inl y => exact congrArg (a.interpret v) (valid _ _ _ _ hx h)
    | inr j =>
      obtain ⟨i,rfl⟩ := j
      have val := (N.requested_iff ok i x).mpr ⟨w,hx,h⟩
      exact req i _ (by unfold reqs; rw [val]; rfl)

theorem mass_eq [∀ v, Inhabited (a.carrier v)] [∀ v, DecidableEq (a.carrier v)]
    (e : N.Free ≃ Fin m) (hP : IsPAG P M0) (valid : N.Effective) (ok : N.Unique)
    (A : Packed a.carrier) (hc : A.scm.toMech.CompatPAG M0) :
    N.mass a A = pastSum (mapPast a.interpret (N.past e)) P A.scm := by
  have red := indexed_sum hP A hc (renamePlan a N.plan0) e (N.reqs a)
  have map := indexed_rename a N.plan0 e N.requested
  have eq : N.event a A.scm.toMech = required (renamePlan a N.plan0) (N.reqs a) A.scm.toMech :=
    funext fun u => propext (N.required_iff a A.scm.toMech u valid ok)
  unfold mass past
  exact (congrArg (fun ev => @SCM.P _ _ _ _ _ _ _ A.scm ev (Classical.decPred _)) eq).trans
    (red.trans (congrArg (fun r => pastSum r P A.scm) map))

theorem past_iff (e : N.Free ≃ Fin m) (hP : IsPAG P M0)
    (valid : N.Effective) (ok : N.Unique) :
    N.Identifiable M0 ↔ CutZero.Identified (N.past e) P M0 := by
  constructor
  · intro hid a inj _ _ L U _ _ _ A K V _ _ _ C ca cc pa pc same
    let A' : Packed a.carrier := { L := L, U := U, scm := A }
    let C' : Packed a.carrier := { L := K, U := V, scm := C }
    exact (N.mass_eq a e hP valid ok A' ca).symm.trans
      ((hid a inj A' C' ca cc pa pc (funext same)).trans (N.mass_eq a e hP valid ok C' cc))
  · intro hid a inj _ _ A C ca cc pa pc same
    exact (N.mass_eq a e hP valid ok A ca).trans
      ((hid a inj _ _ A.scm _ _ C.scm ca cc pa pc (congrFun same)).trans
        (N.mass_eq a e hP valid ok C cc).symm)

#print axioms requested_iff
#print axioms wf
#print axioms distinct
#print axioms required_iff
#print axioms mass_eq
#print axioms past_iff
end CtfLean.CutWorlds.Nested
