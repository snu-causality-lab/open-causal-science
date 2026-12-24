import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutMap
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutModels

/-!
# PAST with an arbitrary enumeration and occurrence-specific requirements

Two responses of the same variable may carry different requirements.
Only the mechanism and parent references are read from the plan.
-/
noncomputable section
namespace CtfLean.CutPast

open Mec Mec.CtfMec Mec.CtfMec.Merge Mec.CtfMec.Zero
open Mec.CtfMec.CutSuccess Mec.CtfMec.FactorId.ModelBridge
open CutModels UniformEvidenceReduction
open scoped Classical

variable {n m : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {P : PMG n} {M0 : ADMG n}

def atIndex (e : I ≃ Fin m) {v : Fin n} : Slot q v → Sym X m
  | .inl x => .spec ⟨v,x⟩
  | .inr j => .idx (e j.val)

def indexed (q : Query I B X) (raw : Plan q) (e : I ≃ Fin m)
    (value : ∀ i, Option (X (q.owner i))) : Past X m where
  var j := q.owner (e.symm j)
  value j := value (e.symm j)
  par j t := atIndex (q := q) e (raw (e.symm j) t)

def required (raw : Plan q) (value : ∀ i, Option (X (q.owner i)))
    {L : Type} {U : L → Type} (M : Mech n X L U) (u : ∀ l, U l) : Prop :=
  ∃ r, Solves raw M u r ∧ ∀ i x, value i = some x → r i = x

theorem indexed_wellFormed (raw : Plan q) (e : I ≃ Fin m) (value : ∀ i, Option (X (q.owner i))) :
    (indexed q raw e value).WellFormed := by
  intro j t
  change (indexed q raw e value).owner (atIndex (q := q) e (raw (e.symm j) t)) = t
  cases raw (e.symm j) t with
  | inl _ => rfl
  | inr r =>
    change q.owner (e.symm (e r.val)) = t
    rw [e.symm_apply_apply, r.property]

theorem indexed_rename (a : NamedAlphabet X) (raw : Plan q) (e : I ≃ Fin m)
    (value : ∀ i, Option (X (q.owner i))) :
    indexed (renameQuery a q) (renamePlan a raw) e
      (fun i => (value i).map (a.interpret (q.owner i))) =
      mapPast a.interpret (indexed q raw e value) := by
  apply congrArg₂ (Past.mk (X := a.carrier) (fun j => q.owner (e.symm j)))
  · rfl
  · funext j t
    change atIndex (q := renameQuery a q) e (renamePlan a raw (e.symm j) t) =
      mapSym a.interpret (atIndex (q := q) e (raw (e.symm j) t))
    unfold renamePlan
    cases raw (e.symm j) t <;> rfl

def enumerate (raw : Plan q) (e : I ≃ Fin m) (value : ∀ i, Option (X (q.owner i)))
    (r : Responses q) : (indexed q raw e value).Assignment := fun j => r (e.symm j)

theorem enumerate_admissible (raw : Plan q) (e : I ≃ Fin m)
    (value : ∀ i, Option (X (q.owner i))) (r : Responses q) :
    (indexed q raw e value).Admissible (enumerate raw e value r) ↔
      ∀ i x, value i = some x → r i = x := by
  constructor
  · intro adm i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact adm j
  · exact fun h j => h (e.symm j)

variable [∀ v, Inhabited (X v)]

theorem enumerate_onto (raw : Plan q) (e : I ≃ Fin m)
    (value : ∀ i, Option (X (q.owner i))) : Function.Surjective (enumerate raw e value) := by
  intro σ
  let pair (j : Fin m) : Σ t, X t := ⟨q.owner (e.symm j), σ j⟩
  refine ⟨fun i => extract (q.owner i) (pair (e i)), ?_⟩
  funext j
  change extract (q.owner (e.symm j)) (pair (e (e.symm j))) = σ j
  rw [e.apply_symm_apply]
  exact extract_mk _ _

theorem indexed_parents (raw : Plan q) (e : I ≃ Fin m) (value : ∀ i, Option (X (q.owner i)))
    (r : Responses q) (j : Fin m) :
    (indexed q raw e value).parents (enumerate raw e value r) j =
      fun v => readSlot r (raw (e.symm j) v) := by
  funext v
  change extract v ((indexed q raw e value).ev (enumerate raw e value r)
    (atIndex (q := q) e (raw (e.symm j) v))) = readSlot r (raw (e.symm j) v)
  cases raw (e.symm j) v with
  | inl x => exact extract_mk v x
  | inr z =>
    obtain ⟨i,rfl⟩ := z
    let pair (x : I) : Σ t, X t := ⟨q.owner x, r x⟩
    change extract (q.owner i) (pair (e.symm (e i))) = r i
    rw [e.symm_apply_apply]
    exact extract_mk _ _

theorem indexed_holds (hP : IsPAG P M0) (A : Packed X) (hc : A.scm.toMech.CompatPAG M0)
    (raw : Plan q) (e : I ≃ Fin m) (value : ∀ i, Option (X (q.owner i)))
    (r : Responses q) (u : ∀ l, A.U l) :
    (∀ j, (indexed q raw e value).Holds A.scm.toMech (possPa P) (enumerate raw e value r) u j) ↔
      Solves raw A.scm.toMech u r := by
  have eq (j : Fin m) :
      (indexed q raw e value).Holds A.scm.toMech (possPa P) (enumerate raw e value r) u j ↔
      step raw A.scm.toMech u r (e.symm j) = r (e.symm j) := by
    change A.scm.toMech.resp (possPa P (q.owner (e.symm j)))
      ((indexed q raw e value).parents (enumerate raw e value r) j) u
      (q.owner (e.symm j)) = r (e.symm j) ↔ _
    unfold step
    rw [Mech.resp_of_pa_subset (self_notMem_possPa hP _) (pa_subset_possPa hP _ hc _),
      indexed_parents]
  constructor
  · intro all i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact (eq j).mp (all j)
  · exact fun sol j => (eq j).mpr (sol (e.symm j))

private def counted (R : Past X m) (P : PMG n) (A : Packed X) (u : ∀ l, A.U l)
    (σ : R.Assignment) : Prop := R.Admissible σ ∧ ∀ i, R.Holds A.scm.toMech (possPa P) σ u i

variable [∀ v, Fintype (X v)]

private theorem indexed_pointwise (hP : IsPAG P M0) (A : Packed X) (hc : A.scm.toMech.CompatPAG M0)
    (raw : Plan q) (e : I ≃ Fin m) (value : ∀ i, Option (X (q.owner i)))
    (u : ∀ l, A.U l) (w : ℝ) :
    (if required raw value A.scm.toMech u then w else 0) =
      ∑ σ : (indexed q raw e value).Assignment,
        if counted (indexed q raw e value) P A u σ then w else 0 := by
  obtain ⟨sol, valid, unique⟩ := response_solution raw A.scm.toMech u
  let one := enumerate raw e value sol
  have implies (σ : (indexed q raw e value).Assignment)
      (h : counted (indexed q raw e value) P A u σ) :
      required raw value A.scm.toMech u ∧ σ = one := by
    obtain ⟨r, rfl⟩ := enumerate_onto raw e value σ
    have solves := (indexed_holds hP A hc raw e value r u).mp h.2
    exact ⟨⟨r,solves,(enumerate_admissible raw e value r).mp h.1⟩,
      congrArg (enumerate raw e value) (unique r solves)⟩
  by_cases yes : required raw value A.scm.toMech u
  · have good : counted (indexed q raw e value) P A u one := by
      obtain ⟨r,solves,holds⟩ := yes
      have eq := unique r solves
      subst r
      exact ⟨(enumerate_admissible raw e value sol).mpr holds,
        (indexed_holds hP A hc raw e value sol u).mpr valid⟩
    rw [ite_eq_left yes, Finset.sum_eq_single one]
    · rw [ite_eq_left good]
    · intro σ _ ne
      exact ite_eq_right (fun h => ne (implies σ h).2)
    · intro h
      exact (h (Finset.mem_univ one)).elim
  · rw [ite_eq_right yes]
    symm
    exact Finset.sum_eq_zero fun σ _ => ite_eq_right (fun h => yes (implies σ h).1)

theorem indexed_sum [∀ v, DecidableEq (X v)]
    (hP : IsPAG P M0) (A : Packed X) (hc : A.scm.toMech.CompatPAG M0)
    (raw : Plan q) (e : I ≃ Fin m) (value : ∀ i, Option (X (q.owner i))) :
    @SCM.P _ _ _ _ _ _ _ A.scm (required raw value A.scm.toMech) (Classical.decPred _) =
      pastSum (indexed q raw e value) P A.scm := by
  unfold pastSum SCM.P
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact indexed_pointwise hP A hc raw e value u (A.scm.prob u)

#print axioms indexed_wellFormed
#print axioms indexed_rename
#print axioms enumerate_admissible
#print axioms enumerate_onto
#print axioms indexed_parents
#print axioms indexed_holds
#print axioms indexed_sum

end CtfLean.CutPast
