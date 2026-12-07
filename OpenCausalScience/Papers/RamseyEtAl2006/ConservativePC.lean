module
public import OpenCausalScience.Discovery.PCStableOracle

/-! # Correctness of the conservative PC algorithm

Ramsey, Zhang and Spirtes, *Adjacency-Faithfulness and Conservative Causal
Inference*, UAI 2006, arXiv:1206.6843 (the posted 8-page PDF carries no version
stamp): [Section 2, the PC algorithm](https://arxiv.org/pdf/1206.6843#page=3),
[Section 3, step S3' and e-patterns](https://arxiv.org/pdf/1206.6843#page=4) and
[Theorem 1](https://arxiv.org/pdf/1206.6843#page=5).

The CI oracle is a Boolean table. `MarkovTable` and `AdjacencyFaithful` are
the Markov and Adjacency-Faithfulness assumptions for the true DAG, for pairs
of single variables; the Markov assumption is used in its global form, every
d-separation being declared an independence. Step S2 is the original
adjacency search with candidates from the current graph (`liveRun`), for
every schedule, with its stopping rule or with at least `n - 1` levels; step
S3' is `cpcDecision` on the candidate sets `Y ⊆ ADJ(P, A)` or
`Y ⊆ ADJ(P, C)`; step S4 is the closure under rules R1–R4 of Meek (1995) using
only the triples left as non-colliders. The output e-pattern represents the
true DAG. Under the standard faithfulness assumption, an exact table, CPC and
PC return the same pattern.

Step S3'(a) of the source is vacuous when no candidate set separates the
pair, while C–M require at least one separating set. Under the Markov
condition a separating set always exists among the candidate sets, so the two
readings agree here.
-/

namespace OpenCausalScience.Papers.RamseyEtAl2006.ConservativePC

open OpenCausalScience.Discovery.PCStable OpenCausalScience.Discovery.PCStableTriples
open OpenCausalScience.Discovery.PCStableOracle
open OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton (Oracle Exact)
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence

@[expose] public section

variable {n : Nat}

/-- Proof of Theorem 1, step S2: under the Markov condition and
Adjacency-Faithfulness the adjacency search returns the skeleton of the DAG,
for every schedule. -/
theorem adjacency_search_correct {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) :
    (liveRun table σ levels).skeleton = skeletonOf G :=
  liveRun_skeleton_eq_skeletonOf valid markov faithful enough

/-- Proof of Theorem 1, step S3': on the true skeleton, a triple decided as a
v-structure is an unshielded collider, a triple left as a non-collider is not
head-to-head, an unshielded collider is never left as a non-collider, and a
separating set exists among the candidate sets. -/
theorem conservative_step_sound {G : DAG n} {table : Oracle n} (markov : MarkovTable G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true) :
    (cpcDecision table (skeletonOf G) x m y = .vStructure → UnshieldedCollider G x m y) ∧
      (cpcDecision table (skeletonOf G) x m y = .nonCollider → ¬ HeadToHead G x m y) ∧
      (UnshieldedCollider G x m y → cpcDecision table (skeletonOf G) x m y ≠ .nonCollider) ∧
      ∃ Z, Separating table (skeletonOf G) x y Z := by
  have facts : ¬ Adjacent G x y ∧ x ≠ y := by
    simp only [unshielded, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at triple
    refine ⟨fun adjacent => ?_, triple.2⟩
    rw [skeletonOf_iff.mpr adjacent] at triple
    cases triple.1.2
  exact ⟨cpcDecision_vStructure_sound markov triple, cpcDecision_nonCollider_sound markov triple,
    cpcDecision_ne_nonCollider markov, separating_exists markov facts.2 facts.1⟩

/-- Proof of Theorem 1, step S4: the orientation rules restricted to the
triples left as non-colliders add only edges of the DAG. -/
theorem orientation_sound {G : DAG n} {table : Oracle n} (markov : MarkovTable G table)
    {a b : Fin n} (oriented : (cpcPattern table (skeletonOf G)).arrow a b) : G.edge a b = true :=
  (cpcPattern_represents markov).arrow_sound a b oriented

/-- Theorem 1 (Correctness of CPC): under the Markov condition and
Adjacency-Faithfulness, the e-pattern returned by CPC represents the true DAG,
for every schedule of step S2. -/
theorem cpc_represents_true_dag {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) :
    Represents (cpcPattern table (liveRun table σ levels).skeleton) G :=
  liveRun_cpcPattern_represents valid markov faithful enough

/-- Theorem 1 for step S2 with its stopping rule: the e-pattern returned when
the rule first holds represents the true DAG. -/
theorem cpc_represents_true_dag_with_stopping {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {level : Nat} (stops : LiveStopsAt table σ level) :
    Represents (cpcPattern table (liveRun table σ level).skeleton) G := by
  rw [liveRun_stopped_eq valid stops]
  exact liveRun_cpcPattern_represents valid markov faithful (Nat.le_max_right _ _)

/-- Theorem 1 with PC-stable as step S2, the CPC-stable algorithm of Colombo
and Maathuis (2014). -/
theorem cpc_stable_represents_true_dag {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) :
    Represents (cpcPattern table (stableRun table σ levels).skeleton) G :=
  stableRun_cpcPattern_represents valid markov faithful enough

/-- The remark after Theorem 1: the arrows and the unshielded non-colliders of
the output are those of the true DAG. -/
theorem output_noncolliders_sound {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) {a b c : Fin n}
    (nc : cpcNonCollider table (liveRun table σ levels).skeleton a b c) : ¬ HeadToHead G a b c := by
  rw [adjacency_search_correct valid markov faithful enough] at nc
  exact cpcNonCollider_sound markov nc

/-- The last remark of Section 3: under the standard faithfulness assumption,
an exact table, CPC leaves no triple ambiguous and orients a v-structure
exactly where PC does. -/
theorem cpc_agrees_with_pc_of_exact {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels)
    {x m y : Fin n} (triple : unshielded (liveRun table σ levels).skeleton x m y = true) :
    cpcDecision table (liveRun table σ levels).skeleton x m y ≠ .ambiguous ∧
      (cpcDecision table (liveRun table σ levels).skeleton x m y = .vStructure ↔
        pcCollider (liveRun table σ levels) x m y = true) := by
  rw [liveRun_pcCollider_iff valid exact enough]
  rw [adjacency_search_correct valid (markovTable_of_exact exact)
    (adjacencyFaithful_of_exact exact) enough] at triple ⊢
  exact ⟨cpcDecision_ne_ambiguous_of_exact exact triple,
    cpcDecision_vStructure_iff_of_exact exact triple⟩

/-- The last remark of Section 3 for the whole output: with an exact table the
pattern of CPC equals the pattern of PC, step S4 included. -/
theorem cpc_pattern_eq_pc_pattern_of_exact {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels) :
    cpcPattern table (liveRun table σ levels).skeleton = pcPattern (liveRun table σ levels) :=
  liveRun_cpcPattern_eq_pcPattern valid exact enough

/-- Faithfulness implies the two assumptions of Theorem 1. -/
theorem exact_implies_assumptions {G : DAG n} {table : Oracle n} (exact : Exact G table) :
    MarkovTable G table ∧ AdjacencyFaithful G table :=
  ⟨markovTable_of_exact exact, adjacencyFaithful_of_exact exact⟩

end

end OpenCausalScience.Papers.RamseyEtAl2006.ConservativePC
