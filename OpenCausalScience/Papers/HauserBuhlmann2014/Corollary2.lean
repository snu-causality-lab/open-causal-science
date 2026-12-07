module
public import OpenCausalScience.Discovery.SeparatingSystem
public import OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph

/-! Hauser and Bühlmann, *Two optimal strategies for active learning of causal models from
interventional data*, arXiv:1205.4174v3 (29 Aug 2013): Corollary 2 on p. 7 and the binary coloring
construction after it on p. 8. https://arxiv.org/abs/1205.4174v3

The interventional Markov equivalence class `D(G)` of the `I`-essential graph `G = E_I(D)` is the
set of DAGs `Equivalent targets D H`, using the graphical criterion of Hauser and Bühlmann (2012),
Theorem 10, which is Theorem 1 here. A line `u — v` of `E_I(D)` is a pair oriented both ways
within the class. Adding targets `J₁, …, J_k` identifies the class when
`E_{I ∪ {J₁, …, J_k}}(D') = D'` for every `D'` in it. The proofs separate the endpoints of every
line, as in the construction after Corollary 2, and reverse a covered arrow for the worst case. -/

namespace OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2

open OpenCausalScience.Discovery.SeparatingSystem
open OpenCausalScience.Papers.Chickering1995.CoveredReversal
open OpenCausalScience.Papers.Chickering1995.Transformation
open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Papers.VermaPearl1990.Equivalence

@[expose] public section

variable {n : Nat}

/-- `u — v` is a line of the interventional essential graph `E_targets(D)`: one DAG of the class
has the arrow `u → v` and another has `v → u`. -/
def Line (targets : List (Target n)) (D : DAG n) (u v : Fin n) : Prop :=
  (∃ H, Equivalent targets D H ∧ H.edge u v = true) ∧
    (∃ H, Equivalent targets D H ∧ H.edge v u = true)

/-- `E_targets(D) = D`: every DAG of the class has the arrows of `D`. -/
def Identified (targets : List (Target n)) (D : DAG n) : Prop :=
  ∀ H, Equivalent targets D H → H.edge = D.edge

/-- Adding the targets `J₁, …, J_k` identifies every DAG of the class of `D`. -/
def IdentifiesClass {k : Nat} (targets : List (Target n)) (D : DAG n) (J : Fin k → Target n) :
    Prop :=
  ∀ D', Equivalent targets D D' → Identified (targets ++ List.ofFn J) D'

private theorem equivalent_refl (targets : List (Target n)) (G : DAG n) :
    Equivalent targets G G :=
  fun _ _ _ _ _ => Iff.rfl

private theorem equivalent_symm {targets : List (Target n)} {G H : DAG n}
    (h : Equivalent targets G H) : Equivalent targets H G :=
  fun t member fixed x y => (h t member fixed x y).symm

private theorem equivalent_trans {targets : List (Target n)} {G H E : DAG n}
    (first : Equivalent targets G H) (second : Equivalent targets H E) :
    Equivalent targets G E :=
  fun t member fixed x y => (first t member fixed x y).trans (second t member fixed x y)

private theorem equivalent_of_append {targets extra : List (Target n)} {G H : DAG n}
    (h : Equivalent (targets ++ extra) G H) : Equivalent targets G H :=
  fun t member => h t (List.mem_append_left _ member)

private theorem conservative_append {targets : List (Target n)} (extra : List (Target n))
    (conservative : Conservative targets) : Conservative (targets ++ extra) := fun v =>
  let ⟨t, member, kept⟩ := conservative v
  ⟨t, List.mem_append_left _ member, kept⟩

/-- Theorem 1 in the graphical form of Hauser and Bühlmann (2012), Theorem 10 (ii)–(iv). -/
theorem equivalent_iff_signature_and_cut_skeletons {targets : List (Target n)}
    (conservative : Conservative targets) {G H : DAG n} :
    Equivalent targets G H ↔
      SameSignature G H ∧ ∀ t ∈ targets, SameSkeleton (cutIncoming G t) (cutIncoming H t) :=
  (cut_dConnections_iff_cut_signatures targets G H).trans
    (cut_signatures_iff_observational_and_cut_skeletons conservative)

theorem line_adjacent {targets : List (Target n)} (conservative : Conservative targets)
    {D : DAG n} {u v : Fin n} (line : Line targets D u v) : Adjacent D u v := by
  obtain ⟨⟨H, equivalent, edge⟩, _⟩ := line
  exact (((equivalent_iff_signature_and_cut_skeletons conservative).mp equivalent).1.1 u v).mpr
    (.inl edge)

theorem line_ne {targets : List (Target n)} {D : DAG n} {u v : Fin n}
    (line : Line targets D u v) : u ≠ v := by
  obtain ⟨⟨H, _, edge⟩, _⟩ := line
  intro same
  subst same
  exact H.no_directed_cycle u (.single edge)

/-- No target of the family separates the endpoints of a line, as in Theorem 2(iv). -/
theorem line_not_separated {targets : List (Target n)} (conservative : Conservative targets)
    {D : DAG n} {u v : Fin n} (line : Line targets D u v) : ∀ t ∈ targets, t u = t v := by
  intro t member
  apply Classical.byContradiction
  intro separated
  obtain ⟨⟨H₁, first, forward⟩, ⟨H₂, second, backward⟩⟩ := line
  obtain ⟨signature, cuts⟩ := (equivalent_iff_signature_and_cut_skeletons conservative).mp
    (equivalent_trans (equivalent_symm first) second)
  have crossing := (cut_skeleton_iff_crossing_directions t signature.1).mp (cuts t member)
  exact H₂.no_directed_cycle u (.extend (.single ((crossing u v separated).mp forward)) backward)

/-- If the added targets separate the endpoints of every line of `E_targets(D)`, every DAG of the
class is identified. Arrows of `E_targets(D)` stay fixed, and each line is oriented by a cut
skeleton (Hauser and Bühlmann 2012, Lemma 47). -/
theorem identified_of_separates_lines {targets : List (Target n)}
    (conservative : Conservative targets) {D : DAG n} {extra : List (Target n)}
    (separates : ∀ u v, Line targets D u v → ∃ t ∈ extra, t u ≠ t v) :
    ∀ D', Equivalent targets D D' → Identified (targets ++ extra) D' := by
  intro D' inClass H equivalent
  obtain ⟨signature, cuts⟩ :=
    (equivalent_iff_signature_and_cut_skeletons (conservative_append extra conservative)).mp
      equivalent
  have inClassH : Equivalent targets D H :=
    equivalent_trans inClass (equivalent_of_append equivalent)
  have keeps : ∀ u v, D'.edge u v = true → H.edge u v = true := by
    intro u v edge
    by_cases line : Line targets D u v
    · obtain ⟨t, member, separated⟩ := separates u v line
      have crossing := (cut_skeleton_iff_crossing_directions t signature.1).mp
        (cuts t (List.mem_append_right _ member))
      exact (crossing u v separated).mp edge
    · rcases (signature.1 u v).mp (.inl edge) with forward | backward
      · exact forward
      · exact (line ⟨⟨D', inClass, edge⟩, ⟨H, inClassH, backward⟩⟩).elim
  funext u v
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro edge
    rcases (signature.1 u v).mpr (.inl edge) with forward | backward
    · exact forward
    · exact (H.no_directed_cycle u (.extend (.single edge) (keeps v u backward))).elim
  · exact keeps u v

/-- Sufficiency in Corollary 2 for targets that separate every line. -/
theorem identifies_of_separates_lines {k : Nat} {targets : List (Target n)}
    (conservative : Conservative targets) {D : DAG n} {J : Fin k → Target n}
    (separates : ∀ u v, Line targets D u v → UnorderedPairCondition J u v) :
    IdentifiesClass targets D J :=
  identified_of_separates_lines conservative fun u v line => by
    obtain ⟨j, differ⟩ := unorderedPairCondition_iff.mp (separates u v line)
    exact ⟨J j, List.mem_ofFn.mpr ⟨j, rfl⟩, differ⟩

/-- An interventional essential graph has a single representative exactly when it has no line. -/
theorem identified_iff_no_line {targets : List (Target n)} (conservative : Conservative targets)
    (D : DAG n) : Identified targets D ↔ ∀ u v, ¬ Line targets D u v := by
  constructor
  · rintro identified u v ⟨⟨H₁, first, forward⟩, ⟨H₂, second, backward⟩⟩
    have same : H₂.edge = H₁.edge := (identified H₂ second).trans (identified H₁ first).symm
    have reversed : H₂.edge u v = true := by rw [same]; exact forward
    exact H₂.no_directed_cycle u (.extend (.single reversed) backward)
  · intro none
    have identified := identified_of_separates_lines (extra := []) conservative
      (fun u v line => (none u v line).elim) D (equivalent_refl targets D)
    rwa [List.append_nil] at identified

/-- The binary targets of a proper coloring of the lines with colors `0, …, 2^k - 1`. -/
theorem identifies_of_coloring {k : Nat} {targets : List (Target n)}
    (conservative : Conservative targets) {D : DAG n} {c : Fin n → Nat}
    (proper : ∀ u v, Line targets D u v → c u ≠ c v) (bounded : ∀ v, c v < 2 ^ k) :
    IdentifiesClass targets D (bitDesign c k) :=
  identifies_of_separates_lines conservative fun u v line =>
    bitDesign_separates (base := 0) (fun w => ⟨Nat.zero_le _, by have := bounded w; omega⟩)
      (proper u v line)

/-- The construction after Corollary 2 as printed: colors `1, …, ω` and the `⌈log₂ ω⌉` lowest
binary positions. -/
theorem identifies_of_coloring_from_one {targets : List (Target n)}
    (conservative : Conservative targets) {D : DAG n} {c : Fin n → Nat} {ω : Nat}
    (proper : ∀ u v, Line targets D u v → c u ≠ c v) (range : ∀ v, 1 ≤ c v ∧ c v ≤ ω) :
    IdentifiesClass targets D (bitDesign c (ceilLog2 ω)) :=
  identifies_of_separates_lines conservative fun u v line =>
    bitDesign_separates (base := 1)
      (fun w => ⟨(range w).1, by
        have := le_two_pow_ceilLog2 ω
        have := (range w).2
        omega⟩)
      (proper u v line)

/-- Reversing a covered arrow whose endpoints no target separates gives another DAG of the class
(Chickering 1995, Lemma 1, with Hauser and Bühlmann 2012, Theorem 10). -/
theorem not_identified_of_covered {targets : List (Target n)} {G : DAG n} {a b : Fin n}
    (forward : G.edge a b = true)
    (covered : ∀ w, w ≠ a → w ≠ b → (G.edge w a = true ↔ G.edge w b = true))
    (unseparated : ∀ t ∈ targets, t a = t b) : ¬ Identified targets G := by
  intro identified
  have R : Reversal G (Reversal.flip G a b forward covered) a b :=
    Reversal.flip_is_covered_reversal G a b forward covered
  have signature := same_dConnections_iff_same_signature.mp (sameDConnections_of_reversal R)
  have equivalent : Equivalent targets G (Reversal.flip G a b forward covered) := by
    intro t member
    apply same_dConnections_after_cut t signature
    apply (cut_skeleton_iff_crossing_directions t signature.1).mpr
    intro x y separated
    apply R.unchanged x y
    · rintro ⟨rfl, rfl⟩
      exact separated (unseparated t member)
    · rintro ⟨rfl, rfl⟩
      exact separated (unseparated t member).symm
  have same := identified _ equivalent
  have reversed : G.edge b a = true := by rw [← same]; exact R.reverse
  exact G.no_directed_cycle a (.extend (.single forward) reversed)

/-- The worst-case half of Corollary 2. Suppose the lines of `E_targets(D)` contain a clique of
size `m > 2^k`, and every line of the clique is covered in some DAG of the class. Then no `k`
added targets identify the class. -/
theorem not_identifies_of_large_clique {k m : Nat} {targets : List (Target n)}
    (conservative : Conservative targets) {D : DAG n} (clique : Fin m → Fin n)
    (lines : ∀ a b, a ≠ b → Line targets D (clique a) (clique b))
    (coverable : ∀ a b, a ≠ b → ∃ G, Equivalent targets D G ∧
      G.edge (clique a) (clique b) = true ∧
      ∀ w, w ≠ clique a → w ≠ clique b →
        (G.edge w (clique a) = true ↔ G.edge w (clique b) = true))
    (J : Fin k → Target n) (few : 2 ^ k < m) : ¬ IdentifiesClass targets D J := by
  intro identifies
  have notSeparating : ¬ SeparatingSystem (fun j a => J j (clique a)) := fun separating =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le few (le_two_pow_of_separatingSystem separating))
  have pair : ∃ a b, a ≠ b ∧ ¬ UnorderedPairCondition (fun j a => J j (clique a)) a b := by
    apply Classical.byContradiction
    intro none
    apply notSeparating
    intro a b distinct
    exact Classical.byContradiction fun h => none ⟨a, b, distinct, h⟩
  obtain ⟨a, b, distinct, unseparatedPair⟩ := pair
  have sameCode : ∀ j, J j (clique a) = J j (clique b) := fun j =>
    Classical.byContradiction fun differ =>
      unseparatedPair (unorderedPairCondition_iff.mpr ⟨j, differ⟩)
  obtain ⟨G, inClass, forward, covered⟩ := coverable a b distinct
  apply not_identified_of_covered forward covered _ (identifies G inClass)
  intro t member
  rcases List.mem_append.mp member with old | new
  · exact line_not_separated conservative (lines a b distinct) t old
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp new
    exact sameCode j

/-- Corollary 2 under explicit hypotheses: a proper coloring of the lines with `ω` colors and a
clique of `ω` lines, each covered in some DAG of the class. Then `k` added targets can identify
the class exactly when `⌈log₂ ω⌉ ≤ k`. -/
theorem identifies_iff_ceilLog2_le {targets : List (Target n)}
    (conservative : Conservative targets) {D : DAG n} {ω : Nat} (c : Fin n → Nat)
    (proper : ∀ u v, Line targets D u v → c u ≠ c v) (colors : ∀ v, c v < ω)
    (clique : Fin ω → Fin n) (lines : ∀ a b, a ≠ b → Line targets D (clique a) (clique b))
    (coverable : ∀ a b, a ≠ b → ∃ G, Equivalent targets D G ∧
      G.edge (clique a) (clique b) = true ∧
      ∀ w, w ≠ clique a → w ≠ clique b →
        (G.edge w (clique a) = true ↔ G.edge w (clique b) = true))
    (k : Nat) : (∃ J : Fin k → Target n, IdentifiesClass targets D J) ↔ ceilLog2 ω ≤ k := by
  constructor
  · rintro ⟨J, identifies⟩
    apply ceilLog2_le_iff.mpr
    apply Classical.byContradiction
    intro small
    exact not_identifies_of_large_clique conservative clique lines coverable J (by omega)
      identifies
  · intro h
    have bound := ceilLog2_le_iff.mp h
    exact ⟨bitDesign c k,
      identifies_of_coloring conservative proper fun v => by have := colors v; omega⟩

end

end OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2
