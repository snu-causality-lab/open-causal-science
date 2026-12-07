module
public import OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2

/-! Corollary 2 of Hauser and Bühlmann (arXiv:1205.4174v3, p. 7) for the complete undirected
essential graph on `n` vertices, whose clique number is `n`. Under observational data its class
contains every complete DAG, and every edge is a line. Placing two vertices first in the order
makes the arrow between them covered. All hypotheses of `identifies_iff_ceilLog2_le` are proved
here. https://arxiv.org/abs/1205.4174v3

With observational data, the added targets identify every DAG exactly when they satisfy the
unordered pair condition of Hyttinen, Eberhardt and Hoyer (2013) for all pairs.
`identifies_every_dag_iff_separatingSystem` proves this graph-level form of the result of Eberhardt
(2007) that they quote on p. 3045. -/

namespace OpenCausalScience.Papers.HauserBuhlmann2014.CompleteGraph

open OpenCausalScience.Discovery.SeparatingSystem
open OpenCausalScience.Papers.Chickering1995.Transformation
open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph
open OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Papers.VermaPearl1990.Equivalence

@[expose] public section

variable {n : Nat}

/-- The DAG with an arrow from every vertex to every vertex of larger rank. -/
def rankedComplete (rank : Fin n → Nat) : DAG n where
  edge u v := decide (rank u < rank v)
  rank := rank
  edge_increases _ _ h := of_decide_eq_true h

/-- The complete DAG in index order. Its observational essential graph is the complete undirected
graph. -/
def indexComplete (n : Nat) : DAG n := rankedComplete Fin.val

/-- Observational data alone, `I = {∅}`. -/
def observational : List (Target n) := [fun _ => false]

theorem observational_conservative : Conservative (observational (n := n)) :=
  fun _ => ⟨fun _ => false, List.mem_cons_self, rfl⟩

/-- Ranks placing `a` first, `b` second and every other vertex after them. -/
def pairFirst (a b : Fin n) (v : Fin n) : Nat :=
  if v = a then 0 else if v = b then 1 else v.val + 2

private theorem pairFirst_injective {a b x y : Fin n} (distinct : a ≠ b)
    (equal : pairFirst a b x = pairFirst a b y) : x = y := by
  by_cases xa : x = a
  · subst x
    by_cases ya : y = a
    · exact ya.symm
    · by_cases yb : y = b
      · simp [pairFirst, distinct.symm, yb] at equal
      · simp [pairFirst, ya, yb] at equal
  · by_cases xb : x = b
    · subst x
      by_cases ya : y = a
      · simp [pairFirst, distinct.symm, ya] at equal
      · by_cases yb : y = b
        · exact yb.symm
        · simp [pairFirst, distinct.symm, ya, yb] at equal
    · by_cases ya : y = a
      · simp [pairFirst, xa, xb, ya] at equal
      · by_cases yb : y = b
        · simp [pairFirst, distinct.symm, xa, xb, yb] at equal
        · apply Fin.ext
          simpa [pairFirst, xa, xb, ya, yb] using equal

private theorem rankedComplete_adjacent {rank : Fin n → Nat}
    (injective : ∀ x y, rank x = rank y → x = y) (u v : Fin n) :
    Adjacent (rankedComplete rank) u v ↔ u ≠ v := by
  constructor
  · rintro (h | h) rfl <;> exact Nat.lt_irrefl _ (of_decide_eq_true h)
  · intro distinct
    have differ : rank u ≠ rank v := fun e => distinct (injective u v e)
    rcases Nat.lt_or_gt_of_ne differ with lt | gt
    · exact .inl (decide_eq_true lt)
    · exact .inr (decide_eq_true gt)

private theorem rankedComplete_sameSignature {r₁ r₂ : Fin n → Nat}
    (injective₁ : ∀ x y, r₁ x = r₁ y → x = y) (injective₂ : ∀ x y, r₂ x = r₂ y → x = y) :
    SameSignature (rankedComplete r₁) (rankedComplete r₂) := by
  refine ⟨fun u v => (rankedComplete_adjacent injective₁ u v).trans
    (rankedComplete_adjacent injective₂ u v).symm, ?_⟩
  intro x m y
  constructor
  · rintro ⟨distinct, absent, _⟩
    exact (absent ((rankedComplete_adjacent injective₁ x y).mpr distinct)).elim
  · rintro ⟨distinct, absent, _⟩
    exact (absent ((rankedComplete_adjacent injective₂ x y).mpr distinct)).elim

private theorem cut_observational_edge (G : DAG n) :
    (cutIncoming G (fun _ => false)).edge = G.edge := by
  funext u v
  simp [cutIncoming]

/-- Observational equivalence is equivalence under `I = {∅}`. -/
theorem observational_equivalent {G H : DAG n} (same : SameDConnections G H) :
    Equivalent observational G H := by
  intro t member
  rw [List.mem_singleton.mp member]
  intro fixed x y
  exact ((same_dConnections_of_edge_eq (cut_observational_edge G)) fixed x y).trans
    ((same fixed x y).trans ((same_dConnections_of_edge_eq (cut_observational_edge H)) fixed x y).symm)

/-- In the DAG ordered by `pairFirst a b`, the arrow `a → b` is covered, and this DAG lies in the
class of `indexComplete n`. -/
theorem pairFirst_covered {a b : Fin n} (distinct : a ≠ b) :
    Equivalent observational (indexComplete n) (rankedComplete (pairFirst a b)) ∧
      (rankedComplete (pairFirst a b)).edge a b = true ∧
      ∀ w, w ≠ a → w ≠ b →
        ((rankedComplete (pairFirst a b)).edge w a = true ↔
          (rankedComplete (pairFirst a b)).edge w b = true) := by
  refine ⟨observational_equivalent (same_dConnections_iff_same_signature.mpr
    (rankedComplete_sameSignature (fun _ _ e => Fin.ext e)
      (fun _ _ e => pairFirst_injective distinct e))), ?_, ?_⟩
  · show decide (pairFirst a b a < pairFirst a b b) = true
    simp [pairFirst, distinct.symm]
  · intro w wa wb
    show decide (pairFirst a b w < pairFirst a b a) = true ↔
      decide (pairFirst a b w < pairFirst a b b) = true
    simp [pairFirst, wa, wb, distinct.symm] <;> omega

/-- Every edge of the complete essential graph is a line. -/
theorem complete_line {u v : Fin n} (distinct : u ≠ v) :
    Line observational (indexComplete n) u v :=
  ⟨⟨_, (pairFirst_covered distinct).1, (pairFirst_covered distinct).2.1⟩,
    ⟨_, (pairFirst_covered (Ne.symm distinct)).1, (pairFirst_covered (Ne.symm distinct)).2.1⟩⟩

/-- Targets added to observational data identify every DAG of the complete class exactly when
they satisfy the unordered pair condition for all pairs. -/
theorem complete_identifies_iff_separatingSystem {k : Nat} (J : Fin k → Target n) :
    IdentifiesClass observational (indexComplete n) J ↔ SeparatingSystem J := by
  constructor
  · intro identifies u v distinct
    apply Classical.byContradiction
    intro unseparated
    have sameCode : ∀ j, J j u = J j v := fun j => Classical.byContradiction fun differ =>
      unseparated (unorderedPairCondition_iff.mpr ⟨j, differ⟩)
    obtain ⟨inClass, forward, covered⟩ := pairFirst_covered distinct
    apply not_identified_of_covered forward covered _ (identifies _ inClass)
    intro t member
    rcases List.mem_append.mp member with old | new
    · rw [List.mem_singleton.mp old]
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp new
      exact sameCode j
  · intro separating
    exact identifies_of_separates_lines observational_conservative
      fun u v line => separating u v (line_ne line)

/-- Rényi's binary design with `⌈log₂ n⌉` targets identifies the complete class. -/
theorem binaryDesign_identifies :
    IdentifiesClass observational (indexComplete n) (binaryDesign (ceilLog2 n) n) :=
  (complete_identifies_iff_separatingSystem _).mpr
    (binaryDesign_separatingSystem (le_two_pow_ceilLog2 n))

/-- Corollary 2 for the complete graph (`ω = n`), derived from the general statement: `k` added
targets can identify the class exactly when `⌈log₂ n⌉ ≤ k`. -/
theorem complete_identifies_iff_ceilLog2_le (k : Nat) :
    (∃ J : Fin k → Target n, IdentifiesClass observational (indexComplete n) J) ↔
      ceilLog2 n ≤ k :=
  identifies_iff_ceilLog2_le observational_conservative Fin.val
    (fun _ _ line e => line_ne line (Fin.ext e)) (fun v => v.isLt) id
    (fun _ _ distinct => complete_line distinct)
    (fun _ _ distinct => ⟨_, pairFirst_covered distinct⟩) k

/-- With observational data, added targets identify every DAG on `n` vertices exactly when they
satisfy the unordered pair condition for all pairs. -/
theorem identifies_every_dag_iff_separatingSystem {k : Nat} (J : Fin k → Target n) :
    (∀ D : DAG n, Identified (observational ++ List.ofFn J) D) ↔ SeparatingSystem J := by
  constructor
  · intro all
    exact (complete_identifies_iff_separatingSystem J).mp fun D' _ => all D'
  · intro separating D
    exact identifies_of_separates_lines observational_conservative
      (fun u v line => separating u v (line_ne line)) D (fun _ _ _ _ _ => Iff.rfl)

end

end OpenCausalScience.Papers.HauserBuhlmann2014.CompleteGraph
