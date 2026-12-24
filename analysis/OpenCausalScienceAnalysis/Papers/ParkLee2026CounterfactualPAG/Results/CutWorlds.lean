import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Graphical
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Worlds

/-! Finite interventions with nested values. Every occurrence has a world
whose inputs are natural, literal, or supplied by a lower ranked world.
We normalize even chains of interventions on the outcome itself.
Distinct occurrences need not have been merged in advance. -/
noncomputable section
namespace CtfLean.CutWorlds
open Mec Mec.CtfMec CutSuccess CutModels CutLabels CutVisit
open UniformEvidenceReduction BowDownward LabLean.Bridge.MecCtf
open FactorId FactorId.ModelBridge FactorId.Conflicts
open CutGeometry PAGRootedCompletion PAGOrdinaryBranchChecks PAGSemanticCircleBuckets
open scoped Classical

variable {n : ℕ} {W B : Type} {X : Fin n → Type}

structure Nested (W : Type) (X : Fin n → Type) where
  plan : Worlds.Plan W X
  rank : W → ℕ
  earlier : ∀ w v z, plan w v = .copy z → rank z < rank w
  require : W → ∀ v, X v → Prop

namespace Nested
variable (N : Nested W X)

abbrev Free := {i : W × Fin n // N.plan i.1 i.2 = .free}
abbrev Source (v : Fin n) := {i : N.Free // i.val.2 = v}
abbrev Coordinate (v : Fin n) := X v ⊕ N.Source v

def here (w : W) (v : Fin n) (h : N.plan w v = .free) : N.Source v :=
  ⟨⟨(w,v),h⟩,rfl⟩

def resolve (w : W) (v : Fin n) : N.Coordinate v :=
  match h : N.plan w v with
  | .free => .inr (N.here w v h)
  | .fixed a => .inl a
  | .copy z => resolve z v
termination_by N.rank w
decreasing_by exact N.earlier w v z h

theorem free_read (w v) (h : N.plan w v = .free) :
    N.resolve w v = .inr (N.here w v h) := by
  rw [resolve]
  split <;> rename_i heq <;> cases h.symm.trans heq; rfl

def demand (i : N.Free) (a : X i.val.2) : Prop :=
  ∃ w, N.require w i.val.2 a ∧ N.resolve w i.val.2 = .inr ⟨i,rfl⟩

def Effective : Prop :=
  ∀ w v x a, N.require w v x → N.resolve w v = .inl a → a = x

def Common (want : Values X) : Prop :=
  ∀ i a, N.demand i a → a = want i.val.2

def query (b : Fin n → B) (want : Values X) (pick : B → Option N.Free) :
    Query N.Free B X :=
  ⟨fun i => i.val.2,b,fun i => ∃ a, N.demand i a,want,pick⟩

variable (b : Fin n → B) (want : Values X) (pick : B → Option N.Free)

def raw : Plan (N.query b want pick) := fun i p => N.resolve i.val.1 p

def rows : Rows (N.query b want pick) where
  intervened i := {v | N.plan i.val.1 v ≠ .free}
  read i p := some (N.resolve i.val.1 p)

theorem prepared (E : Fin n → Fin n → Prop) :
    Prepared (N.rows b want pick) (N.raw b want pick) E := by
  constructor
  · rintro ⟨⟨w,v⟩,h⟩
    exact ⟨fun ne => ne h,congrArg some (N.free_read w v h)⟩
  · intro j v a h free
    have e := Option.some.inj h
    rw [N.free_read _ _ free] at e
    contradiction
  · intro j k v same _
    have free : N.plan j.val.1 k.val.2 = .free := Classical.byContradiction same.1
    have e : N.resolve j.val.1 k.val.2 = .inr ⟨k,rfl⟩ := Option.some.inj same.2
    rw [N.free_read _ _ free] at e
    have world : j.val.1 = k.val.1 := congrArg (fun t : N.Source k.val.2 => t.val.val.1)
      (Sum.inr.inj e)
    change some (N.resolve j.val.1 v) = some (N.resolve k.val.1 v)
    rw [world]

variable {L : Type} {U : L → Type}
variable (a : NamedAlphabet X) (M : Mech n a.carrier L U) (u : ∀ l, U l)

def Solved (t : W → Values a.carrier) : Prop :=
  ∀ w v, t w v =
    match N.plan w v with
    | .free => M.f v (t w) u
    | .fixed x => a.interpret v x
    | .copy z => t z v

def event : Prop := ∃ t, N.Solved a M u t ∧
  ∀ w v x, N.require w v x → t w v = a.interpret v x

abbrev ResponsesAt := Responses (renameQuery a (N.query b want pick))

def scene (r : N.ResponsesAt b want pick a) (w : W) (v : Fin n) :=
  readSlot r (Sum.map (a.interpret v) id (N.resolve w v))

theorem scene_here (r : N.ResponsesAt b want pick a) (i : N.Free) :
    N.scene b want pick a r i.val.1 i.val.2 = r i := by
  unfold scene
  rw [N.free_read _ _ i.property]
  rfl

theorem from_scene (t : W → Values a.carrier) (sol : N.Solved a M u t) (w : W) (v : Fin n) :
    N.scene b want pick a (fun i => t i.val.1 i.val.2) w v = t w v := by
  unfold scene
  rw [resolve]
  split
  · rfl
  · rename_i x h
    have e := sol w v
    rw [h] at e
    exact e.symm
  · rename_i z h
    have e := sol w v
    rw [h] at e
    exact (from_scene t sol z v).trans e.symm
termination_by N.rank w
decreasing_by apply N.earlier w v; assumption

theorem to_scene (r : N.ResponsesAt b want pick a)
    (sol : Solves (renamePlan a (N.raw b want pick)) M u r) :
    N.Solved a M u (N.scene b want pick a r) := by
  intro w v
  cases h : N.plan w v with
  | free =>
    let i : N.Free := ⟨(w,v),h⟩
    exact (N.scene_here b want pick a r i).trans (sol i).symm
  | fixed x =>
    unfold scene
    rw [resolve]
    split <;> rename_i heq <;> cases h.symm.trans heq; rfl
  | copy z =>
    unfold scene
    rw [resolve]
    split <;> rename_i heq <;> cases h.symm.trans heq; rfl

theorem event_iff (consistent : N.Effective) (one : N.Common want) :
    N.event a M u ↔ Event (renamePlan a (N.raw b want pick)) M u := by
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
    · rintro i ⟨x,asked⟩
      have hx := one i x asked
      obtain ⟨w,hw,read⟩ := asked
      have eq := N.from_scene b want pick a M u t sol w i.val.2
      unfold scene at eq
      rw [read] at eq
      exact eq.trans ((req _ _ _ hw).trans (congrArg (a.interpret _) hx))
  · rintro ⟨r,sol,req⟩
    refine ⟨_,N.to_scene b want pick a M u r sol,?_⟩
    intro w v x hx
    unfold scene
    cases e : N.resolve w v with
    | inl y => exact congrArg (a.interpret v) (consistent _ _ _ _ hx e)
    | inr j =>
      obtain ⟨i,rfl⟩ := j
      have d : N.demand i x := ⟨w,hx,e⟩
      rw [one i x d]
      exact req i ⟨x,d⟩

#print axioms prepared
#print axioms from_scene
#print axioms to_scene
#print axioms event_iff
end Nested
end CtfLean.CutWorlds
