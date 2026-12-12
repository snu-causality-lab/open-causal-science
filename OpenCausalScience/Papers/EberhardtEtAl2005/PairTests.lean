module
public import OpenCausalScience.Discovery.SeparatingSystem

/-! # Counts of pair tests under one experiment

Eberhardt, Glymour and Scheines, *On the Number of Experiments Sufficient and in the Worst
Case Necessary to Identify All Causal Relations Among N Variables*, UAI 2005, Lemmas 3.1–3.2
and Figure 2. https://www.its.caltech.edu/~fehardt/papers/EGS_UAI2005.pdf

These results count tests of unordered vertex pairs from the intervention sets. The
interpretation of test outcomes as causal information in the paper uses a DAG with ideal
conditional-independence information. The Lean statements do not model that oracle.
-/

namespace OpenCausalScience.Papers.EberhardtEtAl2005.PairTests

open OpenCausalScience.Discovery.SeparatingSystem

@[expose] public section

variable {n K : Nat}

def targetedVertices (targets : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter targets

def passiveVertices (targets : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter (fun v => !(targets v))

/-- Each pair meeting both sides is stored with the targeted vertex first. -/
def directionalPairs (targets : Fin n → Bool) : List (Fin n × Fin n) :=
  (targetedVertices targets).flatMap fun u => (passiveVertices targets).map fun v => (u, v)

/-- For a vertex list without duplicates, list each unordered pair once in list order. -/
def withinPairs {α : Type} : List α → List (α × α)
  | [] => []
  | u :: rest => (rest.map fun v => (u, v)) ++ withinPairs rest

/-- An adjacency test leaves both endpoints passive. -/
def adjacencyPairs (targets : Fin n → Bool) : List (Fin n × Fin n) :=
  withinPairs (passiveVertices targets)

/-- A zero-information test targets both endpoints. -/
def zeroInformationPairs (targets : Fin n → Bool) : List (Fin n × Fin n) :=
  withinPairs (targetedVertices targets)

private theorem filtered_lengths (vertices : List α) (targets : α → Bool) :
    (vertices.filter targets).length + (vertices.filter (fun v => !(targets v))).length =
      vertices.length := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    cases h : targets v <;> simp [h] <;> omega

private theorem length_cross_pairs (left right : List α) :
    (left.flatMap fun u => right.map fun v => (u, v)).length = left.length * right.length := by
  induction left with
  | nil => simp
  | cons u rest ih =>
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem binom_one (m : Nat) : binom m 1 = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [binom_succ_succ, binom_zero_right, ih]; omega

private theorem length_within_pairs (vertices : List α) :
    (withinPairs vertices).length = binom vertices.length 2 := by
  induction vertices with
  | nil => rfl
  | cons u rest ih =>
    simp only [withinPairs, List.length_append, List.length_map, List.length_cons,
      ih, binom_succ_succ, binom_one]

/-- Lemma 3.1. For K targets among n vertices the three counts are
K(n − K), choose(n − K, 2), and choose(K, 2), respectively. -/
theorem single_experiment_counts (targets : Fin n → Bool) :
    let k := (targetedVertices targets).length
    (directionalPairs targets).length = k * (n - k) ∧
    (adjacencyPairs targets).length = binom (n - k) 2 ∧
    (zeroInformationPairs targets).length = binom k 2 := by
  have sum : (targetedVertices targets).length + (passiveVertices targets).length = n := by
    simpa [targetedVertices, passiveVertices] using filtered_lengths (List.finRange n) targets
  have size : (passiveVertices targets).length = n - (targetedVertices targets).length := by omega
  simp only [directionalPairs, adjacencyPairs, zeroInformationPairs, length_cross_pairs,
    length_within_pairs, size, and_self, eq_self]

theorem mem_directional_pairs_iff (targets : Fin n → Bool) (u v : Fin n) :
    (u, v) ∈ directionalPairs targets ↔ targets u = true ∧ targets v = false := by
  simp [directionalPairs, targetedVertices, passiveVertices]

/-- The directional test of an unordered pair is the existing unordered pair condition. -/
theorem directional_pair_condition_iff (design : Fin K → Fin n → Bool) (u v : Fin n) :
    (∃ k, (u, v) ∈ directionalPairs (design k) ∨ (v, u) ∈ directionalPairs (design k)) ↔
    UnorderedPairCondition design u v := by
  simp only [mem_directional_pairs_iff, UnorderedPairCondition]

/-- The two-test criterion used in the discussion of Figure 2. -/
def PairTestsComplete (design : Fin K → Fin n → Bool) : Prop :=
  ∀ u v, u ≠ v →
    UnorderedPairCondition design u v ∧
    ((∃ k, design k u = false ∧ design k v = false) ∨
      (OrderedPairCondition design u v ∧ OrderedPairCondition design v u))

/-- A separating design in which every vertex is passive at least once satisfies the two-test
criterion. If a directional test targets u, a later or earlier passive occurrence of u either
gives an adjacency test or a directional test in the other direction. -/
theorem pair_tests_complete_of_conservative (design : Fin K → Fin n → Bool)
    (separates : SeparatingSystem design)
    (passiveOccurrence : ∀ v, ∃ k, design k v = false) :
    PairTestsComplete design := by
  intro u v distinct
  have witness := separates u v distinct
  refine ⟨witness, ?_⟩
  obtain ⟨k, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := witness
  · obtain ⟨l, passiveU⟩ := passiveOccurrence u
    cases atV : design l v
    · exact .inl ⟨l, passiveU, atV⟩
    · exact .inr ⟨⟨k, hu, hv⟩, ⟨l, atV, passiveU⟩⟩
  · obtain ⟨l, passiveV⟩ := passiveOccurrence v
    cases atU : design l u
    · exact .inl ⟨l, atU, passiveV⟩
    · exact .inr ⟨⟨l, atU, passiveV⟩, ⟨k, hv, hu⟩⟩

/-- Lemma 3.2 at the level of tests. The shared binary design supplies the witnesses. -/
theorem binary_design_tests_all_pairs {n K : Nat} (fits : n ≤ 2 ^ K) :
    ∀ u v, u ≠ v →
      ∃ k, (u, v) ∈ directionalPairs (binaryDesign K n k) ∨
        (v, u) ∈ directionalPairs (binaryDesign K n k) :=
  fun u v different => (directional_pair_condition_iff _ _ _).mpr
    (binaryDesign_separatingSystem fits u v different)

/-- Figure 2's seven codes omit the all-ones code. -/
theorem figure2_seven_tests : PairTestsComplete (binaryDesign 3 7) :=
  pair_tests_complete_of_conservative _ (binaryDesign_separatingSystem (by decide))
    (by decide)

/-- Figure 2's eight binary codes still separate every pair, but the pair 111 and 000
has neither a passive test nor a directional test with 000 targeted. -/
theorem figure2_eight_tests :
    SeparatingSystem (binaryDesign 3 8) ∧ ¬ PairTestsComplete (binaryDesign 3 8) := by
  refine ⟨binaryDesign_separatingSystem (by decide), ?_⟩
  intro complete
  rcases (complete 7 0 (by decide)).2 with ⟨k, h, _⟩ | ⟨_, reverse⟩
  · have allTargeted : ∀ k : Fin 3, binaryDesign 3 8 k 7 = true := by decide
    simp [allTargeted] at h
  · exact (by decide : ¬ OrderedPairCondition (binaryDesign 3 8) 0 7) reverse

end

end OpenCausalScience.Papers.EberhardtEtAl2005.PairTests
