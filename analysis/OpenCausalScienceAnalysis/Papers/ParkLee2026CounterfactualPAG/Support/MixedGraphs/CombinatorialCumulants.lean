import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteMomentExpansion

/-! The moments of finitely many indexed observables are partition sums.
For nonempty sets these sums determine the cumulants uniquely. -/

namespace CtfLean.CombinatorialCumulants

open CompleteMomentLabels CompleteMomentExpansion BlockPartitionWeights
open scoped BigOperators

variable {Vertex : Type*} {Basis : Vertex → Type*} {K : Type*}
variable [DecidableEq Vertex]

abbrev Partition (active : Finset Vertex) :=
  {pieces : Finset (Finset Vertex) // LabeledPartition pieces id active}

abbrev Family (Basis : Vertex → Type*) (K : Type*) :=
  (active : Finset Vertex) → ((x : ↥active) → Basis x.val) → K

def restrictIndices {active block : Finset Vertex}
    (requested : (x : ↥active) → Basis x.val) (within : block ⊆ active) :
    (x : ↥block) → Basis x.val := fun x => requested ⟨x.val, within x.property⟩

omit [DecidableEq Vertex] in
theorem part_subset {active : Finset Vertex} (p : Partition active) (part : ↥p.val) :
    part.val ⊆ active :=
  fun x hx => (p.property.2.2 x).mpr ⟨part.val, part.property, hx⟩

def singlePart (active : Finset Vertex) (nonempty : active.Nonempty) : Partition active := by
  refine ⟨{active}, ⟨?_, ?_, ?_⟩⟩
  · intro part member
    have same := Finset.mem_singleton.mp member
    exact same.symm ▸ nonempty
  · intro left inLeft right inRight different
    exact (different ((Finset.mem_singleton.mp inLeft).trans (Finset.mem_singleton.mp inRight).symm)).elim
  · intro x
    simp

theorem part_ssubset_of_ne_single {active : Finset Vertex} (p : Partition active)
    (nonempty : active.Nonempty) (proper : p ≠ singlePart active nonempty)
    (part : ↥p.val) : part.val ⊂ active := by
  classical
  refine (Finset.ssubset_iff_subset_ne).mpr ⟨part_subset p part, ?_⟩
  intro same
  apply proper
  apply Subtype.ext
  change p.val = {active}
  have active_mem : active ∈ p.val :=
    Eq.mp (congrArg (fun s : Finset Vertex => s ∈ p.val) same) part.property
  ext candidate
  rw [Finset.mem_singleton]
  refine ⟨?_, fun eq => Eq.mpr (congrArg (fun s : Finset Vertex => s ∈ p.val) eq) active_mem⟩
  intro present
  by_contra different
  obtain ⟨x, inCandidate⟩ := p.property.1 candidate present
  have inActive := part_subset p ⟨candidate, present⟩ inCandidate
  exact Finset.disjoint_left.mp
    (p.property.2.1 candidate present active active_mem different) inCandidate inActive

variable [CommRing K]

def partProduct (values : Family Basis K) {active : Finset Vertex}
    (requested : (x : ↥active) → Basis x.val) (p : Partition active) : K :=
  ∏ part ∈ p.val.attach, values part.val (restrictIndices requested (part_subset p part))

omit [DecidableEq Vertex] in
theorem partProduct_single (values : Family Basis K) {active : Finset Vertex}
    (nonempty : active.Nonempty) (requested : (x : ↥active) → Basis x.val) :
    partProduct values requested (singlePart active nonempty) = values active requested := by
  classical
  let a : ↥((singlePart active nonempty).val) := ⟨active, Finset.mem_singleton.mpr rfl⟩
  have singleton : (singlePart active nonempty).val.attach = {a} := by
    ext b
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp b.property)
  unfold partProduct
  rw [singleton, Finset.prod_singleton]
  rfl

variable [Fintype Vertex]

noncomputable def partitionMoment (values : Family Basis K) : Family Basis K :=
  fun active requested => by
    classical
    exact ∑ p : Partition active, partProduct values requested p

/-- This relation specifies the moment–cumulant equations on nonempty subsets.
The empty-subset argument to `values` is fixed to zero. -/
def HasCumulants (moments values : Family Basis K) : Prop :=
  (∀ requested, values ∅ requested = 0) ∧
    ∀ active requested, active.Nonempty → partitionMoment values active requested = moments active requested

private theorem partitionMoment_eq_proper_plus_single (values : Family Basis K)
    {active : Finset Vertex} (nonempty : active.Nonempty)
    (requested : (x : ↥active) → Basis x.val) :
    partitionMoment values active requested =
      (by
        classical
        exact ∑ p ∈ Finset.univ.erase (singlePart active nonempty), partProduct values requested p) +
      values active requested := by
  classical
  unfold partitionMoment
  rw [← partProduct_single values nonempty requested]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ (singlePart active nonempty))).symm

theorem cumulants_unique {moments left right : Family Basis K}
    (hLeft : HasCumulants moments left) (hRight : HasCumulants moments right) : left = right := by
  classical
  have bySize : ∀ n (active : Finset Vertex), active.card = n →
      ∀ requested, left active requested = right active requested := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro active size requested
      by_cases nonempty : active.Nonempty
      · have equalMoments := (hLeft.2 active requested nonempty).trans
          (hRight.2 active requested nonempty).symm
        rw [partitionMoment_eq_proper_plus_single left nonempty requested,
          partitionMoment_eq_proper_plus_single right nonempty requested] at equalMoments
        have equalLower :
            (∑ p ∈ Finset.univ.erase (singlePart active nonempty), partProduct left requested p) =
              ∑ p ∈ Finset.univ.erase (singlePart active nonempty), partProduct right requested p := by
          apply Finset.sum_congr rfl
          intro p present
          have proper := (Finset.mem_erase.mp present).1
          unfold partProduct
          apply Finset.prod_congr rfl
          intro part _
          have smaller := Finset.card_lt_card (part_ssubset_of_ne_single p nonempty proper part)
          exact ih part.val.card (Nat.lt_of_lt_of_eq smaller size) part.val rfl _
        rw [equalLower] at equalMoments
        exact add_left_cancel equalMoments
      · have empty : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
        subst active
        exact (hLeft.1 requested).trans (hRight.1 requested).symm
  funext active requested
  exact bySize active.card active rfl requested

/-- Compute the cumulants by subtracting partitions into smaller blocks,
working upward in the size of the active set. -/
noncomputable def cumulants (moments : Family Basis K) : Family Basis K := by
  classical
  exact (measure (fun s : Finset Vertex => s.card)).wf.fix
    (fun active previous requested =>
      if nonempty : active.Nonempty then
        moments active requested -
          ∑ p : {p : Partition active // p ≠ singlePart active nonempty},
            ∏ part ∈ p.val.val.attach,
              previous part.val
                (Finset.card_lt_card (part_ssubset_of_ne_single p.val nonempty p.property part))
                (restrictIndices requested (part_subset p.val part))
      else 0)

theorem cumulants_spec (moments : Family Basis K) :
    HasCumulants moments (cumulants moments) := by
  classical
  constructor
  · intro requested
    unfold cumulants
    rw [WellFounded.fix_eq]
    simp
  · intro active requested nonempty
    have recEq : cumulants moments active requested = moments active requested -
        ∑ p : {p : Partition active // p ≠ singlePart active nonempty},
          partProduct (cumulants moments) requested p.val := by
      conv =>
        lhs
        unfold cumulants
        rw [WellFounded.fix_eq]
      simp only [dite_eq_left nonempty]
      rfl
    have subtype_sum :
        (∑ p : {p : Partition active // p ≠ singlePart active nonempty},
          partProduct (cumulants moments) requested p.val) =
          ∑ p ∈ Finset.univ.erase (singlePart active nonempty),
            partProduct (cumulants moments) requested p := by
      symm
      exact Finset.sum_subtype _ (by simp) _
    rw [partitionMoment_eq_proper_plus_single _ nonempty, recEq, subtype_sum]
    exact add_sub_cancel _ _

theorem cumulants_eq_of_partition_moments {moments values : Family Basis K}
    (expansion : HasCumulants moments values) : cumulants moments = values :=
  cumulants_unique (cumulants_spec moments) expansion

variable {admissible : Finset Vertex → Prop}

/-- Extend a coordinate family on admissible blocks by zero on the rest. -/
noncomputable def zeroExtend (target : Label admissible Basis → K) : Family Basis K :=
  fun active requested => by
    classical
    exact if allowed : admissible active then target ⟨⟨active, allowed⟩, requested⟩ else 0

private def allowedParts {active : Finset Vertex} (p : Partition active) : Prop :=
  ∀ block ∈ p.val, admissible block

omit [DecidableEq Vertex] in
theorem partitionMoment_zeroExtend (target : Label admissible Basis → K) (active : Finset Vertex)
    (requested : (x : ↥active) → Basis x.val) :
    partitionMoment (zeroExtend target) active requested =
      (by classical exact
        ∑ p : {pieces : Finset (Finset Vertex) // AdmissiblePartition admissible active pieces},
          ∏ piece ∈ p.val.attach, target (labelForPiece active requested p.property piece)) := by
  classical
  unfold partitionMoment
  rw [← Fintype.sum_subtype_add_sum_subtype (allowedParts (admissible := admissible))
    (partProduct (zeroExtend target) requested)]
  have excluded :
      (∑ p : {p : Partition active // ¬ allowedParts (admissible := admissible) p},
        partProduct (zeroExtend target) requested p.val) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨block, present, bad⟩ : ∃ block ∈ p.val.val, ¬ admissible block := by
      by_contra no_bad
      apply p.property
      intro block present
      by_contra bad
      exact no_bad ⟨block, present, bad⟩
    unfold partProduct
    apply Finset.prod_eq_zero (i := ⟨block, present⟩) (Finset.mem_attach _ _)
    simp only [zeroExtend, dite_eq_right bad]
  rw [excluded, add_zero]
  let equiv : {p : Partition active // allowedParts (admissible := admissible) p} ≃
      {pieces : Finset (Finset Vertex) // AdmissiblePartition admissible active pieces} :=
    { toFun := fun p => ⟨p.val.val, p.val.property, p.property⟩
      invFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Finset.sum_equiv equiv
  · intro p
    exact iff_of_true (Finset.mem_univ p) (Finset.mem_univ (equiv p))
  · intro p _
    unfold partProduct
    apply Finset.prod_congr rfl
    intro piece _
    simp only [zeroExtend, dite_eq_left (p.property piece.val piece.property)]
    rfl

#print axioms cumulants_unique
#print axioms cumulants_spec
#print axioms partitionMoment_zeroExtend

end CtfLean.CombinatorialCumulants
