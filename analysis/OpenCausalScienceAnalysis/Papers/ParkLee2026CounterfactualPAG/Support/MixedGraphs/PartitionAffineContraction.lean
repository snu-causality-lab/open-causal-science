import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PartitionContraction
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.AffinePartitionMoments
import Mathlib.Data.Fintype.Option

/-! The contraction of an affine change of local observables uses the
centered coordinate tensor plus the singleton constant. -/

namespace CtfLean.PartitionAffineContraction

open CombinatorialCumulants PartitionContraction AffinePartitionMoments
open scoped BigOperators

variable {V K : Type} {Old New : V → Type} [DecidableEq V] [CommRing K]
variable [∀ v, Fintype (Old v)]

abbrev AllSome {active : Finset V} (choices : (v : ↥active) → Option (Old v.val)) : Prop :=
  ∀ v, (choices v).isSome

private def allSomeEquiv (active : Finset V) :
    ((v : ↥active) → Old v.val) ≃
      {choices : (v : ↥active) → Option (Old v.val) // AllSome choices} where
  toFun indices := ⟨fun v => some (indices v), fun _ => rfl⟩
  invFun choices v := (choices.val v).get (choices.property v)
  left_inv _ := rfl
  right_inv choices := by
    apply Subtype.ext
    funext v
    have some := choices.property v
    cases h : choices.val v with
    | none => simp [h] at some
    | some choice => simp [h, Option.get_some]

omit [DecidableEq V] [∀ v, Fintype (Old v)] in
private theorem withConstant_onSome (family : Family Old K) (active : Finset V)
    (i : (v : ↥active) → Old v.val) :
    withConstant family active (fun v => some (i v)) = family active i :=
  dite_eq_left (show ∀ v : ↥active, (some (i v)).isSome from fun _ => rfl)

theorem contract_withConstant (family : Family Old K)
    (coeff : ∀ v, New v → Option (Old v) → K)
    (active : Finset V) (requested : (v : ↥active) → New v.val) :
    contract (withConstant family) coeff active requested =
      contract family (fun v b i => coeff v b (some i)) active requested +
        (if active.card = 1 then ∏ v : ↥active, coeff v.val (requested v) none else 0) := by
  classical
  unfold contract
  rw [← Fintype.sum_subtype_add_sum_subtype AllSome]
  have withIndices :
      (∑ choices : {choices : (v : ↥active) → Option (Old v.val) // AllSome choices},
        withConstant family active choices.val *
          ∏ v : ↥active, coeff v.val (requested v) (choices.val v)) =
      ∑ i : (v : ↥active) → Old v.val,
        family active i * ∏ v : ↥active, coeff v.val (requested v) (some (i v)) := by
    symm
    apply Finset.sum_equiv (allSomeEquiv active)
    · intro i
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
    · intro i _
      change family active i * _ = withConstant family active (fun v => some (i v)) * _
      rw [withConstant_onSome]
      rfl
  rw [withIndices]
  congr 1
  by_cases singleton : active.card = 1
  · rw [ite_eq_left singleton]
    obtain ⟨x, justX⟩ := Finset.card_eq_one.mp singleton
    let site : ↥active := ⟨x, justX.symm ▸ Finset.mem_singleton_self x⟩
    have allSite (v : ↥active) : v = site :=
      Subtype.ext (Finset.mem_singleton.mp (justX ▸ v.property))
    have notAllSome : ¬ AllSome (fun v : ↥active => (none : Option (Old v.val))) := by
      intro h
      exact Bool.noConfusion (h site)
    let noIndices : {choices : (v : ↥active) → Option (Old v.val) // ¬ AllSome choices} :=
      ⟨fun _ => none, notAllSome⟩
    have allAbsent
        (choices : {choices : (v : ↥active) → Option (Old v.val) // ¬ AllSome choices}) :
        choices = noIndices := by
      apply Subtype.ext
      funext v
      have atSiteNone : choices.val site = none := by
        cases pick : choices.val site with
        | none => rfl
        | some chosen =>
          apply False.elim
          apply choices.property
          intro w
          have same : w = site := allSite w
          subst w
          simp [pick]
      have same := allSite v
      subst v
      exact atSiteNone
    rw [Finset.sum_eq_single noIndices]
    · simp only [noIndices, withConstant, dite_eq_right notAllSome, ite_eq_left singleton, one_mul]
    · intro choice _ different
      exact (different (allAbsent choice)).elim
    · intro missing
      exact (missing (Finset.mem_univ _)).elim
  · rw [ite_eq_right singleton]
    apply Finset.sum_eq_zero
    intro choices _
    simp only [withConstant, dite_eq_right choices.property, ite_eq_right singleton, zero_mul]

#print axioms contract_withConstant

end CtfLean.PartitionAffineContraction
