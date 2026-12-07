module
public import Std

/-! # Separating systems of intervention experiments

Hyttinen, Eberhardt and Hoyer, *Experiment Selection for Causal Discovery*, JMLR 14 (2013)
3041–3071, §§2–4. https://jmlr.org/papers/v14/hyttinen13a.html

An experiment `E_k = (J_k, U_k)` intervenes on `J_k ⊆ V` and passively observes the remaining
variables `U_k = V \ J_k` (p. 3042). `K` experiments over the variables `Fin n` form a family
`J : Fin K → Fin n → Bool`. The index set of a variable lists the experiments that intervene on
it (p. 3049). This module proves Lemmas 8 and 10, the exact minimum in Eq. (1), and the
constructions behind Eq. (2). The matching bound in Eq. (2) needs Sperner's theorem and is proved
in the Mathlib analysis package. The binary coding of a labelling also gives the targets
constructed from a vertex coloring after Corollary 2 of Hauser and Bühlmann (2014).
-/

namespace OpenCausalScience.Discovery.SeparatingSystem

@[expose] public section

variable {K n : Nat}

/-! ## Pair conditions and index sets -/

/-- Definition 1 for the unordered pair `{i, j}`: some experiment intervenes on one of the two
variables and passively observes the other. -/
def UnorderedPairCondition (J : Fin K → Fin n → Bool) (i j : Fin n) : Prop :=
  ∃ k, (J k i = true ∧ J k j = false) ∨ (J k j = true ∧ J k i = false)

/-- Definition 2 for the ordered pair `(i, j)`: some experiment intervenes on `i` and passively
observes `j`. -/
def OrderedPairCondition (J : Fin K → Fin n → Bool) (i j : Fin n) : Prop :=
  ∃ k, J k i = true ∧ J k j = false

/-- The unordered pair condition for all pairs, that is, a separating system (Definition 4). -/
def SeparatingSystem (J : Fin K → Fin n → Bool) : Prop :=
  ∀ i j, i ≠ j → UnorderedPairCondition J i j

/-- The ordered pair condition for all ordered pairs, that is, a completely separating system
(Definition 5). -/
def CompletelySeparatingSystem (J : Fin K → Fin n → Bool) : Prop :=
  ∀ i j, i ≠ j → OrderedPairCondition J i j

/-- The index set `I_i = {k | x_i ∈ J_k}` as a Boolean vector over the experiments. -/
def indexSet (J : Fin K → Fin n → Bool) (i : Fin n) : Fin K → Bool := fun k => J k i

/-- Inclusion of index sets. -/
def Included (a b : Fin K → Bool) : Prop := ∀ k, a k = true → b k = true

instance (J : Fin K → Fin n → Bool) (i j : Fin n) : Decidable (UnorderedPairCondition J i j) :=
  inferInstanceAs (Decidable (∃ k, (J k i = true ∧ J k j = false) ∨ (J k j = true ∧ J k i = false)))

instance (J : Fin K → Fin n → Bool) (i j : Fin n) : Decidable (OrderedPairCondition J i j) :=
  inferInstanceAs (Decidable (∃ k, J k i = true ∧ J k j = false))

instance (J : Fin K → Fin n → Bool) : Decidable (SeparatingSystem J) :=
  inferInstanceAs (Decidable (∀ i j, i ≠ j → UnorderedPairCondition J i j))

instance (J : Fin K → Fin n → Bool) : Decidable (CompletelySeparatingSystem J) :=
  inferInstanceAs (Decidable (∀ i j, i ≠ j → OrderedPairCondition J i j))

theorem unorderedPairCondition_iff {J : Fin K → Fin n → Bool} {i j : Fin n} :
    UnorderedPairCondition J i j ↔ ∃ k, J k i ≠ J k j := by
  constructor
  · rintro ⟨k, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩
    · exact ⟨k, by rw [hi, hj]; decide⟩
    · exact ⟨k, by rw [hi, hj]; decide⟩
  · rintro ⟨k, differ⟩
    refine ⟨k, ?_⟩
    cases hi : J k i <;> cases hj : J k j <;> rw [hi, hj] at differ
    · exact (differ rfl).elim
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact (differ rfl).elim

/-- Lemma 8: the unordered pair condition holds for all pairs exactly when the index sets are
distinct. -/
theorem separatingSystem_iff_indexSets_distinct (J : Fin K → Fin n → Bool) :
    SeparatingSystem J ↔ ∀ i j, i ≠ j → indexSet J i ≠ indexSet J j := by
  constructor
  · intro h i j distinct same
    obtain ⟨k, differ⟩ := unorderedPairCondition_iff.mp (h i j distinct)
    exact differ (congrFun same k)
  · intro h i j distinct
    apply unorderedPairCondition_iff.mpr
    apply Classical.byContradiction
    intro none
    apply h i j distinct
    funext k
    exact Classical.byContradiction fun differ => none ⟨k, differ⟩

/-- Lemma 10: the ordered pair condition holds for all ordered pairs exactly when the index sets
form an antichain. -/
theorem completelySeparatingSystem_iff_indexSets_antichain (J : Fin K → Fin n → Bool) :
    CompletelySeparatingSystem J ↔ ∀ i j, i ≠ j → ¬ Included (indexSet J i) (indexSet J j) := by
  constructor
  · intro h i j distinct included
    obtain ⟨k, hi, hj⟩ := h i j distinct
    have reached : J k j = true := included k hi
    exact Bool.false_ne_true (hj.symm.trans reached)
  · intro h i j distinct
    apply Classical.byContradiction
    intro none
    apply h i j distinct
    intro k hk
    show J k j = true
    cases hj : J k j
    · exact (none ⟨k, hk, hj⟩).elim
    · rfl

theorem separatingSystem_of_completelySeparatingSystem {J : Fin K → Fin n → Bool}
    (h : CompletelySeparatingSystem J) : SeparatingSystem J := by
  intro i j distinct
  obtain ⟨k, hi, hj⟩ := h i j distinct
  exact ⟨k, .inl ⟨hi, hj⟩⟩

/-! ## Least values found by search -/

/-- Upward search from `start` for the first value satisfying `p`, examining `fuel + 1`
values. -/
def searchFrom (p : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if p start then start else searchFrom p (start + 1) fuel

private theorem searchFrom_spec (p : Nat → Bool) :
    ∀ (fuel start m : Nat), start ≤ m → m ≤ start + fuel → p m = true →
      p (searchFrom p start fuel) = true ∧
        ∀ m', start ≤ m' → p m' = true → searchFrom p start fuel ≤ m'
  | 0, start, m, low, high, hm => by
    have same : m = start := by omega
    subst same
    exact ⟨hm, fun _ low' _ => low'⟩
  | fuel + 1, start, m, low, high, hm => by
    by_cases hs : p start = true
    · have here : searchFrom p start (fuel + 1) = start := by simp [searchFrom, hs]
      rw [here]
      exact ⟨hs, fun _ low' _ => low'⟩
    · have later : searchFrom p start (fuel + 1) = searchFrom p (start + 1) fuel := by
        simp [searchFrom, hs]
      rw [later]
      have moved : m ≠ start := fun e => hs (by rw [← e]; exact hm)
      obtain ⟨found, least⟩ := searchFrom_spec p fuel (start + 1) m (by omega) (by omega) hm
      refine ⟨found, fun m' low' hm' => least m' ?_ hm'⟩
      have : m' ≠ start := fun e => hs (by rw [← e]; exact hm')
      omega

/-- For a monotone predicate with a witness below the search bound, the search returns its least
value. -/
theorem search_le_iff {p : Nat → Bool} (mono : ∀ a b, a ≤ b → p a = true → p b = true)
    {bound : Nat} (witness : p bound = true) (K : Nat) :
    searchFrom p 0 bound ≤ K ↔ p K = true := by
  obtain ⟨found, least⟩ :=
    searchFrom_spec p bound 0 bound (Nat.zero_le _) (by omega) witness
  exact ⟨fun le => mono _ _ le found, fun hK => least K (Nat.zero_le _) hK⟩

/-! ## Eq. (1): separating systems -/

/-- `⌈log₂ n⌉` for `n ≥ 1`: the least `K` with `n ≤ 2 ^ K` (and `0` for `n = 0`). -/
def ceilLog2 (n : Nat) : Nat := searchFrom (fun K => decide (n ≤ 2 ^ K)) 0 n

theorem ceilLog2_le_iff {n K : Nat} : ceilLog2 n ≤ K ↔ n ≤ 2 ^ K :=
  (search_le_iff (p := fun K => decide (n ≤ 2 ^ K))
    (fun _ _ le h => decide_eq_true
      (Nat.le_trans (of_decide_eq_true h) (Nat.pow_le_pow_right (by decide) le)))
    (bound := n) (decide_eq_true (Nat.le_of_lt Nat.lt_two_pow_self)) K).trans decide_eq_true_iff

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n :=
  ceilLog2_le_iff.mp (Nat.le_refl _)

/-- Binary coding of a labelling `c`: experiment `k` intervenes on the variables whose label has
bit `k` equal to `1`. -/
def bitDesign (c : Fin n → Nat) (K : Nat) : Fin K → Fin n → Bool :=
  fun k v => (c v).testBit k.val

/-- Two distinct numbers in a window of `2 ^ K` consecutive values differ in one of their `K`
lowest binary digits. -/
theorem exists_low_bit_ne {a b base K : Nat} (ha : base ≤ a) (ha' : a < base + 2 ^ K)
    (hb : base ≤ b) (hb' : b < base + 2 ^ K) (distinct : a ≠ b) :
    ∃ j, j < K ∧ a.testBit j ≠ b.testBit j := by
  apply Classical.byContradiction
  intro none
  have low : a % 2 ^ K = b % 2 ^ K := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < K
    · have same : a.testBit j = b.testBit j :=
        Classical.byContradiction fun differ => none ⟨j, hj, differ⟩
      simp [hj, same]
    · simp [hj]
  rcases Nat.lt_or_gt_of_ne distinct with lt | gt
  · have zero : (b - a) % 2 ^ K = 0 := Nat.sub_mod_eq_zero_of_mod_eq low.symm
    have self : (b - a) % 2 ^ K = b - a := Nat.mod_eq_of_lt (by omega)
    omega
  · have zero : (a - b) % 2 ^ K = 0 := Nat.sub_mod_eq_zero_of_mod_eq low
    have self : (a - b) % 2 ^ K = a - b := Nat.mod_eq_of_lt (by omega)
    omega

/-- Labels in a window of `2 ^ K` consecutive values: the binary coding separates every pair
with distinct labels. -/
theorem bitDesign_separates {c : Fin n → Nat} {base K : Nat}
    (window : ∀ v, base ≤ c v ∧ c v < base + 2 ^ K) {u v : Fin n} (distinct : c u ≠ c v) :
    UnorderedPairCondition (bitDesign c K) u v := by
  obtain ⟨j, hj, differ⟩ :=
    exists_low_bit_ne (window u).1 (window u).2 (window v).1 (window v).2 distinct
  exact unorderedPairCondition_iff.mpr ⟨⟨j, hj⟩, differ⟩

/-- Rényi's construction (p. 3049): the index sets are distinct binary numbers. -/
def binaryDesign (K n : Nat) : Fin K → Fin n → Bool := bitDesign Fin.val K

theorem binaryDesign_separatingSystem (h : n ≤ 2 ^ K) : SeparatingSystem (binaryDesign K n) :=
  fun _ _ distinct => bitDesign_separates (base := 0)
    (fun v => ⟨Nat.zero_le _, by have := v.isLt; omega⟩) (fun e => distinct (Fin.ext e))

/-- Prefix a bit to a Boolean vector. -/
def consBit (b : Bool) (c : Fin K → Bool) : Fin (K + 1) → Bool :=
  fun k => if h : k.val = 0 then b else c ⟨k.val - 1, by omega⟩

/-- Drop the first bit of a Boolean vector. -/
def tailBits (c : Fin (K + 1) → Bool) : Fin K → Bool := fun k => c k.succ

theorem consBit_zero (b : Bool) (c : Fin K → Bool) : consBit b c 0 = b := by
  simp [consBit]

theorem consBit_succ (b : Bool) (c : Fin K → Bool) (k : Fin K) : consBit b c k.succ = c k := by
  simp [consBit]

theorem tailBits_consBit (b : Bool) (c : Fin K → Bool) : tailBits (consBit b c) = c :=
  funext fun k => consBit_succ b c k

theorem consBit_head_tail (c : Fin (K + 1) → Bool) : consBit (c 0) (tailBits c) = c := by
  funext k
  by_cases h : k.val = 0
  · have zero : k = 0 := Fin.ext h
    subst zero
    exact consBit_zero _ _
  · have succ : k = Fin.succ ⟨k.val - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [succ, consBit_succ]
    rfl

private theorem consBit_injective {b : Bool} {c d : Fin K → Bool}
    (h : consBit b c = consBit b d) : c = d := by
  rw [← tailBits_consBit b c, ← tailBits_consBit b d, h]

private theorem consBit_ne {c d : Fin K → Bool} : consBit true c ≠ consBit false d := by
  intro h
  have := congrFun h 0
  rw [consBit_zero, consBit_zero] at this
  exact Bool.noConfusion this

/-- All Boolean vectors of length `K`. -/
def allCodes : (K : Nat) → List (Fin K → Bool)
  | 0 => [fun _ => false]
  | K + 1 => (allCodes K).map (consBit false) ++ (allCodes K).map (consBit true)

theorem length_allCodes : ∀ K, (allCodes K).length = 2 ^ K
  | 0 => rfl
  | K + 1 => by
    simp only [allCodes, List.length_append, List.length_map, length_allCodes K, Nat.pow_succ]
    omega

theorem mem_allCodes : ∀ {K : Nat} (c : Fin K → Bool), c ∈ allCodes K
  | 0, c => by
    have empty : c = fun _ => false := funext fun k => k.elim0
    rw [empty]
    exact List.mem_singleton.mpr rfl
  | K + 1, c => by
    rw [← consBit_head_tail c]
    have mem := mem_allCodes (tailBits c)
    simp only [allCodes]
    cases c 0
    · exact List.mem_append_left _ (List.mem_map_of_mem mem)
    · exact List.mem_append_right _ (List.mem_map_of_mem mem)

/-- An injective assignment of length-`K` Boolean vectors to `n` variables needs `n ≤ 2 ^ K`. -/
theorem le_two_pow_of_injective {f : Fin n → Fin K → Bool} (inj : ∀ i j, f i = f j → i = j) :
    n ≤ 2 ^ K := by
  have nodup : ((List.finRange n).map f).Nodup :=
    List.Pairwise.map f (fun a b distinct same => distinct (inj a b same)) (List.nodup_finRange n)
  have bound := nodup.length_le_of_subset (l₂ := allCodes K) (fun c _ => mem_allCodes c)
  simpa [length_allCodes] using bound

/-- The counting half of Eq. (1): `K` experiments allow at most `2 ^ K` distinct index sets. -/
theorem le_two_pow_of_separatingSystem {J : Fin K → Fin n → Bool} (h : SeparatingSystem J) :
    n ≤ 2 ^ K :=
  le_two_pow_of_injective (f := indexSet J) fun i j same =>
    Classical.byContradiction fun distinct =>
      (separatingSystem_iff_indexSets_distinct J).mp h i j distinct same

/-- Eq. (1): `K` experiments satisfy the unordered pair condition for all pairs of `n` variables
exactly when `⌈log₂ n⌉ ≤ K`. -/
theorem exists_separatingSystem_iff (n K : Nat) :
    (∃ J : Fin K → Fin n → Bool, SeparatingSystem J) ↔ ceilLog2 n ≤ K := by
  rw [ceilLog2_le_iff]
  exact ⟨fun ⟨_, h⟩ => le_two_pow_of_separatingSystem h,
    fun h => ⟨binaryDesign K n, binaryDesign_separatingSystem h⟩⟩

/-! ## Eq. (2): completely separating systems -/

/-- Binomial coefficients by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | K + 1, r + 1 => binom K r + binom K (r + 1)

theorem binom_zero_right (K : Nat) : binom K 0 = 1 := by
  cases K <;> rfl

theorem binom_zero_succ (r : Nat) : binom 0 (r + 1) = 0 := rfl

theorem binom_succ_succ (K r : Nat) : binom (K + 1) (r + 1) = binom K r + binom K (r + 1) := rfl

/-- The number of experiments intervening on a variable with this index set. -/
def weight : (K : Nat) → (Fin K → Bool) → Nat
  | 0, _ => 0
  | K + 1, c => (if c 0 then 1 else 0) + weight K (tailBits c)

theorem weight_consBit (b : Bool) (c : Fin K → Bool) :
    weight (K + 1) (consBit b c) = (if b then 1 else 0) + weight K c := by
  simp only [weight, consBit_zero, tailBits_consBit]

/-- A strictly larger index set has strictly larger size. -/
theorem weight_lt_of_included : ∀ {K : Nat} {a b : Fin K → Bool},
    Included a b → a ≠ b → weight K a < weight K b
  | 0, a, b, _, distinct => (distinct (funext fun k => k.elim0)).elim
  | K + 1, a, b, included, distinct => by
    rw [← consBit_head_tail a, ← consBit_head_tail b, weight_consBit, weight_consBit]
    have tailIncluded : Included (tailBits a) (tailBits b) := fun k h => included k.succ h
    have head : a 0 = true → b 0 = true := included 0
    by_cases sameTail : tailBits a = tailBits b
    · rw [sameTail]
      have headDiffers : a 0 ≠ b 0 := by
        intro same
        apply distinct
        rw [← consBit_head_tail a, ← consBit_head_tail b, same, sameTail]
      cases ha : a 0 <;> cases hb : b 0 <;> simp_all
    · have tail := weight_lt_of_included tailIncluded sameTail
      cases ha : a 0 <;> cases hb : b 0 <;> simp_all <;> omega

/-- Distinct index sets of the same size are incomparable. -/
theorem not_included_of_weight_eq {a b : Fin K → Bool} (same : weight K a = weight K b)
    (distinct : a ≠ b) : ¬ Included a b :=
  fun included => Nat.lt_irrefl _ (same ▸ weight_lt_of_included included distinct)

/-- p. 3052: distinct index sets of a common size form a completely separating system. -/
theorem completelySeparatingSystem_of_constant_weight {J : Fin K → Fin n → Bool} {r : Nat}
    (size : ∀ i, weight K (indexSet J i) = r)
    (distinct : ∀ i j, i ≠ j → indexSet J i ≠ indexSet J j) : CompletelySeparatingSystem J :=
  (completelySeparatingSystem_iff_indexSets_antichain J).mpr fun i j ne =>
    not_included_of_weight_eq ((size i).trans (size j).symm) (distinct i j ne)

/-- An enumeration of the Boolean vectors of length `K` with exactly `r` entries `true`. -/
def codesOfWeight : (K r : Nat) → List (Fin K → Bool)
  | _, 0 => [fun _ => false]
  | 0, _ + 1 => []
  | K + 1, r + 1 =>
    (codesOfWeight K r).map (consBit true) ++ (codesOfWeight K (r + 1)).map (consBit false)

theorem length_codesOfWeight : ∀ K r, (codesOfWeight K r).length = binom K r
  | K, 0 => by cases K <;> rfl
  | 0, _ + 1 => rfl
  | K + 1, r + 1 => by
    simp only [codesOfWeight, List.length_append, List.length_map, length_codesOfWeight K r,
      length_codesOfWeight K (r + 1), binom_succ_succ]

private theorem weight_false : ∀ K, weight K (fun _ => false) = 0
  | 0 => rfl
  | K + 1 => by
    simp only [weight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact weight_false K

theorem weight_of_mem_codesOfWeight : ∀ {K r : Nat} {c : Fin K → Bool},
    c ∈ codesOfWeight K r → weight K c = r
  | K, 0, c, mem => by
    have empty : codesOfWeight K 0 = [fun _ => false] := by cases K <;> rfl
    rw [empty, List.mem_singleton] at mem
    rw [mem]
    exact weight_false K
  | 0, _ + 1, _, mem => by simp [codesOfWeight] at mem
  | K + 1, r + 1, c, mem => by
    simp only [codesOfWeight, List.mem_append, List.mem_map] at mem
    rcases mem with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [weight_consBit, weight_of_mem_codesOfWeight hd]
      simp only [↓reduceIte]
      omega
    · rw [weight_consBit, weight_of_mem_codesOfWeight hd]
      simp

theorem nodup_codesOfWeight : ∀ K r, (codesOfWeight K r).Nodup
  | K, 0 => by
    have empty : codesOfWeight K 0 = [fun _ => false] := by cases K <;> rfl
    rw [empty]
    exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | 0, _ + 1 => List.nodup_nil
  | K + 1, r + 1 => by
    simp only [codesOfWeight]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun _ _ ne same => ne (consBit_injective same))
        (nodup_codesOfWeight K r)
    · exact List.Pairwise.map _ (fun _ _ ne same => ne (consBit_injective same))
        (nodup_codesOfWeight K (r + 1))
    · intro a ha b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hb
      exact consBit_ne

/-- Spencer's construction (p. 3052): the first `n` index sets of size `r` in a fixed
enumeration. -/
def constantWeightDesign (K r n : Nat) : Fin K → Fin n → Bool := fun k i =>
  if h : i.val < (codesOfWeight K r).length then (codesOfWeight K r)[i.val] k else false

private theorem indexSet_constantWeightDesign {K r n : Nat} (bound : n ≤ binom K r) (i : Fin n) :
    ∃ h : i.val < (codesOfWeight K r).length,
      indexSet (constantWeightDesign K r n) i = (codesOfWeight K r)[i.val] := by
  have h : i.val < (codesOfWeight K r).length := by
    rw [length_codesOfWeight]
    have := i.isLt
    omega
  exact ⟨h, funext fun k => by simp [indexSet, constantWeightDesign, h]⟩

theorem constantWeightDesign_completelySeparating {K r n : Nat} (bound : n ≤ binom K r) :
    CompletelySeparatingSystem (constantWeightDesign K r n) := by
  apply completelySeparatingSystem_of_constant_weight (r := r)
  · intro i
    obtain ⟨h, eq⟩ := indexSet_constantWeightDesign bound i
    rw [eq]
    exact weight_of_mem_codesOfWeight (List.getElem_mem h)
  · intro i j distinct same
    obtain ⟨hi, eqi⟩ := indexSet_constantWeightDesign bound i
    obtain ⟨hj, eqj⟩ := indexSet_constantWeightDesign bound j
    rw [eqi, eqj] at same
    exact distinct (Fin.ext ((nodup_codesOfWeight K r).getElem_inj.mp same))

theorem binom_le_succ (K r : Nat) : binom K r ≤ binom (K + 1) r := by
  cases r with
  | zero => rw [binom_zero_right, binom_zero_right]; exact Nat.le_refl 1
  | succ r => rw [binom_succ_succ]; exact Nat.le_add_left _ _

theorem binom_le_succ_succ (K r : Nat) : binom K r ≤ binom (K + 1) (r + 1) := by
  rw [binom_succ_succ]
  exact Nat.le_add_right _ _

theorem middle_binom_le_succ (K : Nat) : binom K (K / 2) ≤ binom (K + 1) ((K + 1) / 2) := by
  by_cases even : K % 2 = 0
  · have same : (K + 1) / 2 = K / 2 := by omega
    rw [same]
    exact binom_le_succ K (K / 2)
  · have next : (K + 1) / 2 = K / 2 + 1 := by omega
    rw [next]
    exact binom_le_succ_succ K (K / 2)

theorem middle_binom_mono {K K' : Nat} (h : K ≤ K') : binom K (K / 2) ≤ binom K' (K' / 2) := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (middle_binom_le_succ _)

theorem two_pow_le_binom_double : ∀ m, 2 ^ m ≤ binom (2 * m) m
  | 0 => by decide
  | m + 1 => by
    have ih := two_pow_le_binom_double m
    have shape : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [shape, binom_succ_succ]
    have left := binom_le_succ (2 * m) m
    have right := binom_le_succ_succ (2 * m) m
    rw [Nat.pow_succ]
    omega

/-- The least `K` with `n ≤ binom K ⌊K/2⌋`, the right side of Eq. (2). -/
def orderedMinimum (n : Nat) : Nat :=
  searchFrom (fun K => decide (n ≤ binom K (K / 2))) 0 (2 * n)

theorem orderedMinimum_le_iff {n K : Nat} : orderedMinimum n ≤ K ↔ n ≤ binom K (K / 2) := by
  have witness : n ≤ binom (2 * n) (2 * n / 2) := by
    have half : 2 * n / 2 = n := by omega
    rw [half]
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (two_pow_le_binom_double n)
  exact (search_le_iff (p := fun K => decide (n ≤ binom K (K / 2)))
    (fun _ _ le h => decide_eq_true (Nat.le_trans (of_decide_eq_true h) (middle_binom_mono le)))
    (bound := 2 * n) (decide_eq_true witness) K).trans decide_eq_true_iff

/-- The construction half of Eq. (2). -/
theorem exists_completelySeparatingSystem_of_orderedMinimum_le (h : orderedMinimum n ≤ K) :
    ∃ J : Fin K → Fin n → Bool, CompletelySeparatingSystem J :=
  ⟨constantWeightDesign K (K / 2) n,
    constantWeightDesign_completelySeparating (orderedMinimum_le_iff.mp h)⟩

/-- A completely separating system is separating, so the minimum in Eq. (1) is at most the
minimum in Eq. (2). -/
theorem ceilLog2_le_orderedMinimum (n : Nat) : ceilLog2 n ≤ orderedMinimum n := by
  obtain ⟨J, h⟩ :=
    exists_completelySeparatingSystem_of_orderedMinimum_le (n := n) (Nat.le_refl _)
  exact (exists_separatingSystem_iff n _).mp ⟨J, separatingSystem_of_completelySeparatingSystem h⟩

end

end OpenCausalScience.Discovery.SeparatingSystem
