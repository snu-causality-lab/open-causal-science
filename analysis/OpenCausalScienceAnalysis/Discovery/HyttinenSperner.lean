module
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import OpenCausalScience.Discovery.SeparatingSystem

/-! # Sperner's theorem and Eq. (2) of Hyttinen, Eberhardt and Hoyer (2013)

Hyttinen, Eberhardt and Hoyer, *Experiment Selection for Causal Discovery*, JMLR 14 (2013)
3041–3071, Lemma 10, Theorem 11 and Eq. (2), pp. 3050–3052.
https://jmlr.org/papers/v14/hyttinen13a.html

By Lemma 10 the index sets of a completely separating system form an antichain of `n` distinct
subsets of the `K` experiments. Mathlib's `IsAntichain.sperner` bounds its size by
`choose K ⌊K/2⌋`. The constant-weight construction of
`OpenCausalScience.Discovery.SeparatingSystem` attains the bound, so `orderedMinimum n`, the least
`K` with `n ≤ choose K ⌊K/2⌋`, is the least number of experiments satisfying the ordered pair
condition for all ordered pairs.
-/

namespace OpenCausalScienceAnalysis.Discovery.HyttinenSperner

open OpenCausalScience.Discovery.SeparatingSystem

@[expose] public section

/-- Pascal's rule `binom` agrees with Mathlib's binomial coefficient. -/
theorem binom_eq_choose : ∀ K r : ℕ, binom K r = K.choose r
  | K, 0 => by rw [binom_zero_right, Nat.choose_zero_right]
  | 0, r + 1 => by
    rw [binom_zero_succ]
    exact (Nat.choose_zero_succ r).symm
  | K + 1, r + 1 => by
    rw [binom_succ_succ, Nat.choose_succ_succ', binom_eq_choose K r, binom_eq_choose K (r + 1)]

/-- The index set of a variable as a finite set of experiments. -/
def indexFinset {K n : ℕ} (J : Fin K → Fin n → Bool) (i : Fin n) : Finset (Fin K) :=
  Finset.univ.filter fun k => J k i = true

theorem mem_indexFinset {K n : ℕ} {J : Fin K → Fin n → Bool} {i : Fin n} {k : Fin K} :
    k ∈ indexFinset J i ↔ J k i = true := by
  simp [indexFinset]

theorem indexFinset_subset_iff {K n : ℕ} {J : Fin K → Fin n → Bool} {i j : Fin n} :
    indexFinset J i ⊆ indexFinset J j ↔ Included (indexSet J i) (indexSet J j) := by
  rw [Finset.subset_iff]
  constructor
  · intro h k hk
    have member : k ∈ indexFinset J i := mem_indexFinset.mpr hk
    have reached : J k j = true := mem_indexFinset.mp (h member)
    exact reached
  · intro h k hk
    have start : J k i = true := mem_indexFinset.mp hk
    have reached : indexSet J j k = true := h k start
    exact mem_indexFinset.mpr reached

/-- Theorem 11 applied through Lemma 10: a completely separating system on `n` variables with
`K` experiments has `n ≤ choose K ⌊K/2⌋`. -/
theorem le_choose_of_completelySeparatingSystem {K n : ℕ} {J : Fin K → Fin n → Bool}
    (h : CompletelySeparatingSystem J) : n ≤ K.choose (K / 2) := by
  have antichain := (completelySeparatingSystem_iff_indexSets_antichain J).mp h
  have eq_of_subset : ∀ i j, indexFinset J i ⊆ indexFinset J j → i = j := fun i j sub =>
    Classical.byContradiction fun distinct =>
      antichain i j distinct (indexFinset_subset_iff.mp sub)
  have injective : Function.Injective (indexFinset J) := fun i j same =>
    eq_of_subset i j (fun k hk => same ▸ hk)
  have family : IsAntichain (· ⊆ ·) (SetLike.coe (Finset.univ.image (indexFinset J))) := by
    rintro s hs t ht distinct sub
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact distinct (congrArg (indexFinset J) (eq_of_subset i j sub))
  have bound := family.sperner
  rw [Finset.card_image_of_injective _ injective, Finset.card_fin, Fintype.card_fin] at bound
  exact bound

/-- A completely separating system with `K` experiments exists exactly when
`n ≤ choose K ⌊K/2⌋`. The constant-weight design attains Sperner's bound. -/
theorem exists_completelySeparatingSystem_iff (n K : ℕ) :
    (∃ J : Fin K → Fin n → Bool, CompletelySeparatingSystem J) ↔ n ≤ K.choose (K / 2) := by
  constructor
  · rintro ⟨J, h⟩
    exact le_choose_of_completelySeparatingSystem h
  · intro h
    refine ⟨constantWeightDesign K (K / 2) n, constantWeightDesign_completelySeparating ?_⟩
    rw [binom_eq_choose]
    exact h

/-- Eq. (2): `K` experiments can satisfy the ordered pair condition for all ordered pairs exactly
when `orderedMinimum n ≤ K`. -/
theorem exists_completelySeparatingSystem_iff_orderedMinimum_le (n K : ℕ) :
    (∃ J : Fin K → Fin n → Bool, CompletelySeparatingSystem J) ↔ orderedMinimum n ≤ K := by
  rw [exists_completelySeparatingSystem_iff, orderedMinimum_le_iff, binom_eq_choose]

theorem le_middle_choose_orderedMinimum (n : ℕ) :
    n ≤ (orderedMinimum n).choose (orderedMinimum n / 2) := by
  rw [← binom_eq_choose]
  exact orderedMinimum_le_iff.mp (Nat.le_refl _)

theorem exists_middle_choose_ge (n : ℕ) : ∃ K : ℕ, n ≤ K.choose (K / 2) :=
  ⟨orderedMinimum n, le_middle_choose_orderedMinimum n⟩

/-- Eq. (2) as printed: `c(n) = min {K : choose K ⌊K/2⌋ ≥ n}`. -/
theorem orderedMinimum_eq_find (n : ℕ) :
    orderedMinimum n = Nat.find (exists_middle_choose_ge n) := by
  apply Nat.le_antisymm
  · apply orderedMinimum_le_iff.mpr
    rw [binom_eq_choose]
    exact Nat.find_spec (exists_middle_choose_ge n)
  · exact Nat.find_min' (exists_middle_choose_ge n) (le_middle_choose_orderedMinimum n)

end

end OpenCausalScienceAnalysis.Discovery.HyttinenSperner
