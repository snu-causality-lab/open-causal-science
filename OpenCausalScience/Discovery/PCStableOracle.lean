module
public import OpenCausalScience.Discovery.PCStableTriples
public import OpenCausalScience.Graph.Moralization

/-! # PC-stable and conservative PC with a table that respects a DAG

Colombo and Maathuis (JMLR 15, 2014),
[Theorem 2](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=12) and
[Theorem 4](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=14),
and Ramsey, Zhang and Spirtes (UAI 2006),
[Theorem 1](https://arxiv.org/pdf/1206.6843#page=5).

The table answers conditional-independence queries. `MarkovTable` asks it to
declare every d-separation with a disjoint query independent.
`AdjacencyFaithful` asks it to declare adjacent variables dependent given
every set avoiding both. Together they fix the skeleton found by PC-stable
and by the original adjacency step, for every schedule. The CPC decisions
are then sound: a v-structure is an unshielded collider and a non-collider is
not head-to-head. With an exact table every unshielded triple is decided and
the rule of PC with stored separating sets finds exactly the unshielded
colliders. Rules R1–R4 of Meek (1995), restricted to triples decided as
non-colliders, orient only true edges, and the output e-pattern represents
the DAG. With an exact table the pattern of CPC equals the pattern of PC.
-/

namespace OpenCausalScience.Discovery.PCStableOracle

open OpenCausalScience.Discovery.PCStable OpenCausalScience.Discovery.PCStableTriples

open OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton (Oracle Exact)
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Moralization

@[expose] public section

variable {n : Nat}

/-! ## Symmetry of d-connection -/

private theorem swap_relevant {G : DAG n} {L R : Fin n → Bool} {C : Conditioning G}
    {v : Fin n} (rel : (Query.mk L R C).relevant v) : (Query.mk R L C).relevant v := by
  rcases rel with active | left | right
  · exact .inl active
  · exact .inr (.inr left)
  · exact .inr (.inl right)

private theorem swap_moral_edge {G : DAG n} {L R : Fin n → Bool} {C : Conditioning G}
    {u v : Fin n} (edge : (Query.mk L R C).MoralEdge u v) : (Query.mk R L C).MoralEdge v u where
  sourceRelevant := swap_relevant edge.targetRelevant
  targetRelevant := swap_relevant edge.sourceRelevant
  sourceOutside := edge.targetOutside
  targetOutside := edge.sourceOutside
  distinct := edge.distinct.symm
  connection := by
    rcases edge.connection with forward | backward | ⟨c, rel, first, second⟩
    · exact .inr (.inl forward)
    · exact .inl backward
    · exact .inr (.inr ⟨c, swap_relevant rel, second, first⟩)

private theorem moral_walk_snoc {G : DAG n} {Q : Query G} {u v w : Fin n}
    (first : Q.MoralWalk u v) (last : Q.MoralEdge v w) : Q.MoralWalk u w := by
  induction first with
  | nil => exact .cons last (.nil _)
  | cons edge _ ih => exact .cons edge (ih last)

private theorem swap_moral_walk {G : DAG n} {L R : Fin n → Bool} {C : Conditioning G}
    {u v : Fin n} (walk : (Query.mk L R C).MoralWalk u v) : (Query.mk R L C).MoralWalk v u := by
  induction walk with
  | nil u => exact .nil u
  | cons edge _ ih => exact moral_walk_snoc ih (swap_moral_edge edge)

/-- d-connection is symmetric, through the ancestral moral graph. -/
theorem dConnected_symm {G : DAG n} {C : Conditioning G} {x y : Fin n}
    (route : DConnected C x y) : DConnected C y x := by
  have outside (z : Fin n) (hz : C.member z = false) :
      ∀ v, (v == z) = true → C.member v = false := by
    intro v hv
    rw [beq_iff_eq.mp hv]
    exact hz
  obtain ⟨a, b, ha, hb, walk⟩ :=
    ((Query.mk (· == x) (· == y) C).dConnection_iff_moralConnection
      (outside x route.1) (outside y route.2.1)).mp
      ⟨x, y, beq_self_eq_true x, beq_self_eq_true y, route⟩
  obtain ⟨c, d, hc, hd, connected⟩ :=
    ((Query.mk (· == y) (· == x) C).dConnection_iff_moralConnection
      (outside y route.2.1) (outside x route.1)).mpr ⟨b, a, hb, ha, swap_moral_walk walk⟩
  obtain rfl : c = y := beq_iff_eq.mp hc
  obtain rfl : d = x := beq_iff_eq.mp hd
  exact connected

/-! ## Tables that respect a DAG -/

/-- The Markov condition for a table: every d-separation with a disjoint
query is declared an independence. -/
def MarkovTable (G : DAG n) (table : Oracle n) : Prop :=
  ∀ x y S, x ≠ y → S x = false → S y = false →
    ¬ DConnected (Conditioning.ofPredicate G S) x y → table x y S = true

/-- Adjacency-Faithfulness (Ramsey et al. 2006, Implication 1): adjacent variables
are declared dependent given every set avoiding both. -/
def AdjacencyFaithful (G : DAG n) (table : Oracle n) : Prop :=
  ∀ x y S, Adjacent G x y → S x = false → S y = false → table x y S = false

theorem adjacent_ne {G : DAG n} {x y : Fin n} (adjacent : Adjacent G x y) : x ≠ y := by
  rintro rfl
  rcases adjacent with edge | edge <;> exact Nat.lt_irrefl _ (G.edge_increases _ _ edge)

theorem adjacent_comm {G : DAG n} {x y : Fin n} : Adjacent G x y ↔ Adjacent G y x :=
  ⟨Or.symm, Or.symm⟩

theorem markovTable_of_exact {G : DAG n} {table : Oracle n} (exact : Exact G table) :
    MarkovTable G table :=
  fun x y S distinct xOut yOut separated => (exact x y S distinct xOut yOut).mpr separated

theorem adjacencyFaithful_of_exact {G : DAG n} {table : Oracle n} (exact : Exact G table) :
    AdjacencyFaithful G table := by
  intro x y S adjacent xOut yOut
  apply Bool.eq_false_iff.mpr
  intro independent
  exact (exact x y S (adjacent_ne adjacent) xOut yOut).mp independent
    (adjacent_dConnected _ adjacent xOut yOut)

/-- The skeleton of a DAG. -/
def skeletonOf (G : DAG n) : Skeleton n := fun x y => G.edge x y || G.edge y x

theorem skeletonOf_iff {G : DAG n} {x y : Fin n} : skeletonOf G x y = true ↔ Adjacent G x y := by
  simp [skeletonOf, Adjacent]

theorem skeletonOf_symmetric (G : DAG n) : Symmetric (skeletonOf G) :=
  fun _ _ => Bool.or_comm _ _

/-- The parents of a vertex, as a vertex set. -/
def parentSet (G : DAG n) (x : Fin n) : VertexSet n := fun p => G.edge p x

private theorem parentSet_self (G : DAG n) (x : Fin n) : parentSet G x x = false :=
  Bool.eq_false_iff.mpr fun edge => Nat.lt_irrefl _ (G.edge_increases _ _ edge)

private theorem parentSet_other {G : DAG n} {x y : Fin n} (missing : ¬ Adjacent G x y) :
    parentSet G x y = false :=
  Bool.eq_false_iff.mpr fun edge => missing (.inr edge)

private theorem parentSet_adjacent {G : DAG n} {x v : Fin n} (member : parentSet G x v = true) :
    Adjacent G x v :=
  .inr member

/-- For nonadjacent distinct vertices, the parents of one endpoint d-separate
the pair, in both orders. -/
theorem parent_dSeparation {G : DAG n} {x y : Fin n} (distinct : x ≠ y)
    (missing : ¬ Adjacent G x y) :
    (¬ DConnected (Conditioning.ofPredicate G (parentSet G x)) x y ∧
        ¬ DConnected (Conditioning.ofPredicate G (parentSet G x)) y x) ∨
      (¬ DConnected (Conditioning.ofPredicate G (parentSet G y)) x y ∧
        ¬ DConnected (Conditioning.ofPredicate G (parentSet G y)) y x) := by
  rcases nonadjacent_has_separator distinct missing with sep | sep
  · exact .inl ⟨sep, fun route => sep (dConnected_symm route)⟩
  · exact .inr ⟨fun route => sep (dConnected_symm route), sep⟩

/-! ## The skeleton of PC-stable -/

theorem stableSkeleton_of_adjacent {G : DAG n} {table : Oracle n}
    (faithful : AdjacencyFaithful G table) {x y : Fin n} (adjacent : Adjacent G x y) :
    ∀ levels, stableSkeleton table levels x y = true
  | 0 => by simp [stableSkeleton, complete, adjacent_ne adjacent]
  | levels + 1 => by
    show nextSkeleton table levels (stableSkeleton table levels) x y = true
    rw [nextSkeleton_true_iff]
    refine ⟨stableSkeleton_of_adjacent faithful adjacent levels, ?_, ?_⟩
    · rintro ⟨S, candidate, separating⟩
      rw [faithful x y S adjacent candidate.left_out candidate.right_out] at separating
      cases separating
    · rintro ⟨S, candidate, separating⟩
      rw [faithful y x S (adjacent_comm.mp adjacent) candidate.left_out candidate.right_out]
        at separating
      cases separating

private theorem parentSet_candidate_of {G : DAG n} {C : Skeleton n} {x y : Fin n}
    (kept : ∀ v, parentSet G x v = true → C x v = true) (missing : ¬ Adjacent G x y) :
    Candidate C (card (parentSet G x)) x y (parentSet G x) := by
  refine ⟨fun v member => ⟨kept v member, ?_, ?_⟩, rfl⟩
  · rintro rfl
    rw [parentSet_self] at member
    cases member
  · rintro rfl
    rw [parentSet_other missing] at member
    cases member

private theorem parentSet_candidate {G : DAG n} {table : Oracle n}
    (faithful : AdjacencyFaithful G table) {x y : Fin n} (missing : ¬ Adjacent G x y)
    (levels : Nat) :
    Candidate (stableSkeleton table levels) (card (parentSet G x)) x y (parentSet G x) :=
  parentSet_candidate_of (fun _ member =>
    stableSkeleton_of_adjacent faithful (parentSet_adjacent member) levels) missing

theorem stableSkeleton_of_not_adjacent {G : DAG n} {table : Oracle n}
    (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table) {x y : Fin n}
    (distinct : x ≠ y) (missing : ¬ Adjacent G x y) {levels : Nat} (enough : n - 1 ≤ levels) :
    stableSkeleton table levels x y = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  rcases parent_dSeparation distinct missing with ⟨sep, _⟩ | ⟨_, sep⟩
  · have bound := card_add_two_le distinct (parentSet_self G x) (parentSet_other missing)
    have later := stableSkeleton_antitone table (show card (parentSet G x) + 1 ≤ levels by omega)
      present
    exact (nextSkeleton_true_iff.mp later).2.1 ⟨_, parentSet_candidate faithful missing _,
      markov x y _ distinct (parentSet_self G x) (parentSet_other missing) sep⟩
  · have missing' : ¬ Adjacent G y x := fun h => missing (adjacent_comm.mp h)
    have bound := card_add_two_le distinct.symm (parentSet_self G y) (parentSet_other missing')
    have later := stableSkeleton_antitone table (show card (parentSet G y) + 1 ≤ levels by omega)
      present
    exact (nextSkeleton_true_iff.mp later).2.2 ⟨_, parentSet_candidate faithful missing' _,
      markov y x _ distinct.symm (parentSet_self G y) (parentSet_other missing') sep⟩

/-- Under the Markov condition and Adjacency-Faithfulness the order-free
skeleton of PC-stable is the skeleton of the DAG from level `n - 1` on. -/
theorem stableSkeleton_eq_skeletonOf {G : DAG n} {table : Oracle n}
    (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table) {levels : Nat}
    (enough : n - 1 ≤ levels) : stableSkeleton table levels = skeletonOf G := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [skeletonOf_iff]
  constructor
  · intro present
    apply Classical.byContradiction
    intro missing
    rw [stableSkeleton_of_not_adjacent markov faithful (stableSkeleton_ne present) missing enough]
      at present
    cases present
  · exact fun adjacent => stableSkeleton_of_adjacent faithful adjacent levels

theorem stableRun_skeleton_eq_skeletonOf {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) :
    (stableRun table σ levels).skeleton = skeletonOf G := by
  rw [stableRun_skeleton valid, stableSkeleton_eq_skeletonOf markov faithful enough]

/-! ## The skeleton of the original adjacency step -/

private def KeepsDAG (G : DAG n) (t : State n) : Prop :=
  Symmetric t.skeleton ∧ ∀ x y, Adjacent G x y → t.skeleton x y = true

private theorem keepsDAG_step {G : DAG n} {table : Oracle n} (faithful : AdjacencyFaithful G table)
    {cands : List (VertexSet n)} {t : State n} (keeps : KeepsDAG G t) (i j : Fin n)
    (avoid : ∀ S ∈ cands, S i = false ∧ S j = false) :
    KeepsDAG G (testPair table cands t i j) := by
  obtain ⟨symm, adjacent⟩ := keeps
  refine ⟨testPair_symmetric symm i j, fun x y adj => ?_⟩
  rcases testPair_cases table cands t i j with
    ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, S, inside, separating, eq⟩
  · rw [eq]
    exact adjacent x y adj
  · rw [eq]
    exact adjacent x y adj
  · rw [eq, removeEdge_skeleton]
    by_cases pair : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
    · have adjIJ : Adjacent G i j := by
        rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact adj
        · exact adjacent_comm.mp adj
      obtain ⟨iOut, jOut⟩ := avoid S inside
      rw [faithful i j S adjIJ iOut jOut] at separating
      cases separating
    · rw [ite_eq_right pair]
      exact adjacent x y adj

private theorem liveRun_keepsDAG {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (faithful : AdjacencyFaithful G table) :
    ∀ levels, KeepsDAG G (liveRun table σ levels)
  | 0 => ⟨fun x y => by simp only [liveRun, initial, complete]; exact bne_comm,
      fun x y adj => by simp [liveRun, initial, complete, adjacent_ne adj]⟩
  | levels + 1 =>
    sweep_induction (KeepsDAG G) (fun t p _ keeps => keepsDAG_step faithful keeps p.1 p.2
      (fun S inside => by
        have candidate := (valid.exact levels t.skeleton p.1 p.2 S).mp inside
        exact ⟨candidate.left_out, candidate.right_out⟩))
      (liveRun_keepsDAG valid faithful levels)

private theorem liveRun_removes {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (faithful : AdjacencyFaithful G table) {x y : Fin n}
    (missing : ¬ Adjacent G x y) (separating : table x y (parentSet G x) = true) :
    (liveRun table σ (card (parentSet G x) + 1)).skeleton x y = false := by
  let level := card (parentSet G x)
  let s := liveRun table σ level
  change (liveLevel table σ level s).skeleton x y = false
  cases before : s.skeleton x y with
  | false =>
    exact Bool.eq_false_iff.mpr fun present => by
      rw [sweep_skeleton_le present] at before
      cases before
  | true =>
    apply sweep_removes (KeepsDAG G)
      (fun t p _ keeps => keepsDAG_step faithful keeps p.1 p.2 (fun S inside => by
        have candidate := (valid.exact level t.skeleton p.1 p.2 S).mp inside
        exact ⟨candidate.left_out, candidate.right_out⟩))
      (valid.covers level s.skeleton x y before)
      (fun t keeps _ => ⟨parentSet G x, (valid.exact level t.skeleton x y _).mpr
        (parentSet_candidate_of (fun v member => keeps.2 x v (parentSet_adjacent member))
          missing), separating⟩)
      (liveRun_keepsDAG valid faithful level)

/-- Under the Markov condition and Adjacency-Faithfulness the original
adjacency step, with candidates from the current graph, also finds the
skeleton of the DAG, for every schedule. -/
theorem liveRun_skeleton_eq_skeletonOf {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) :
    (liveRun table σ levels).skeleton = skeletonOf G := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [skeletonOf_iff]
  constructor
  · intro present
    have distinct := liveRun_ne present
    apply Classical.byContradiction
    intro missing
    have missing' : ¬ Adjacent G y x := fun h => missing (adjacent_comm.mp h)
    rcases parent_dSeparation distinct missing with ⟨sep, _⟩ | ⟨_, sep⟩
    · have bound := card_add_two_le distinct (parentSet_self G x) (parentSet_other missing)
      have gone := liveRun_removes valid faithful missing
        (markov x y _ distinct (parentSet_self G x) (parentSet_other missing) sep)
      rw [liveRun_antitone (show card (parentSet G x) + 1 ≤ levels by omega) present] at gone
      cases gone
    · have bound := card_add_two_le distinct.symm (parentSet_self G y) (parentSet_other missing')
      have gone := liveRun_removes (σ := σ) valid faithful missing'
        (markov y x _ distinct.symm (parentSet_self G y) (parentSet_other missing') sep)
      have present' : (liveRun table σ levels).skeleton y x = true := by
        rw [liveRun_symmetric]
        exact present
      rw [liveRun_antitone (show card (parentSet G y) + 1 ≤ levels by omega) present'] at gone
      cases gone
  · exact fun adjacent => (liveRun_keepsDAG valid faithful levels).2 x y adjacent

/-! ## Soundness of the conservative decisions -/

private theorem parentSet_separating {G : DAG n} {table : Oracle n}
    (markov : MarkovTable G table) {x y : Fin n} (distinct : x ≠ y)
    (missing : ¬ Adjacent G x y) :
    ∃ Z, Separating table (skeletonOf G) x y Z ∧ Z x = false ∧ Z y = false ∧
      ¬ DConnected (Conditioning.ofPredicate G Z) x y := by
  have missing' : ¬ Adjacent G y x := fun h => missing (adjacent_comm.mp h)
  rcases parent_dSeparation distinct missing with ⟨sep, _⟩ | ⟨sep, _⟩
  · refine ⟨parentSet G x, ⟨.inl fun v member => skeletonOf_iff.mpr (parentSet_adjacent member),
      markov x y _ distinct (parentSet_self G x) (parentSet_other missing) sep⟩,
      parentSet_self G x, parentSet_other missing, sep⟩
  · refine ⟨parentSet G y, ⟨.inr fun v member => skeletonOf_iff.mpr (parentSet_adjacent member),
      markov x y _ distinct (parentSet_other missing') (parentSet_self G y) sep⟩,
      parentSet_other missing', parentSet_self G y, sep⟩

private theorem unshielded_facts {G : DAG n} {x m y : Fin n}
    (triple : unshielded (skeletonOf G) x m y = true) :
    Adjacent G x m ∧ Adjacent G y m ∧ ¬ Adjacent G x y ∧ x ≠ y := by
  simp only [unshielded, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at triple
  obtain ⟨⟨⟨xm, my⟩, xy⟩, distinct⟩ := triple
  refine ⟨skeletonOf_iff.mp xm, adjacent_comm.mp (skeletonOf_iff.mp my), fun adj => ?_, distinct⟩
  rw [skeletonOf_iff.mpr adj] at xy
  cases xy

theorem unshielded_of_collider {G : DAG n} {x m y : Fin n}
    (collider : UnshieldedCollider G x m y) : unshielded (skeletonOf G) x m y = true := by
  obtain ⟨distinct, missing, xm, ym⟩ := collider
  have xy : G.edge x y = false := Bool.eq_false_iff.mpr fun h => missing (.inl h)
  have yx : G.edge y x = false := Bool.eq_false_iff.mpr fun h => missing (.inr h)
  simp [unshielded, skeletonOf, xm, ym, distinct, xy, yx]

/-- Under the Markov condition every nonadjacent pair has a separating set
among the candidate sets of the conservative rule. -/
theorem separating_exists {G : DAG n} {table : Oracle n} (markov : MarkovTable G table)
    {x y : Fin n} (distinct : x ≠ y) (missing : ¬ Adjacent G x y) :
    ∃ Z, Separating table (skeletonOf G) x y Z :=
  let ⟨Z, sep, _⟩ := parentSet_separating markov distinct missing
  ⟨Z, sep⟩

/-- Ramsey et al. 2006, proof of Theorem 1, case S3'(a): a triple decided as a
v-structure is an unshielded collider. -/
theorem cpcDecision_vStructure_sound {G : DAG n} {table : Oracle n} (markov : MarkovTable G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true)
    (decided : cpcDecision table (skeletonOf G) x m y = .vStructure) :
    UnshieldedCollider G x m y := by
  obtain ⟨xm, ym, missing, distinct⟩ := unshielded_facts triple
  obtain ⟨Z, sep, xOut, yOut, separated⟩ := parentSet_separating markov distinct missing
  have omitted := (cpcDecision_eq_vStructure_iff.mp decided).2 Z sep
  exact ⟨distinct, missing, (middle_omitted_iff_headToHead_of_separating _ xm ym distinct xOut yOut
    separated).mp omitted⟩

/-- Ramsey et al. 2006, proof of Theorem 1, case S3'(b): a triple decided as a
non-collider is not head-to-head. -/
theorem cpcDecision_nonCollider_sound {G : DAG n} {table : Oracle n}
    (markov : MarkovTable G table) {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true)
    (decided : cpcDecision table (skeletonOf G) x m y = .nonCollider) : ¬ HeadToHead G x m y := by
  obtain ⟨xm, ym, missing, distinct⟩ := unshielded_facts triple
  obtain ⟨Z, sep, xOut, yOut, separated⟩ := parentSet_separating markov distinct missing
  have contained := (cpcDecision_eq_nonCollider_iff.mp decided).2 Z sep
  intro collider
  have omitted := (middle_omitted_iff_headToHead_of_separating _ xm ym distinct xOut yOut
    separated).mpr collider
  change Z m = false at omitted
  rw [contained] at omitted
  cases omitted

/-- An unshielded collider of the DAG is never decided as a non-collider. -/
theorem cpcDecision_ne_nonCollider {G : DAG n} {table : Oracle n} (markov : MarkovTable G table)
    {x m y : Fin n} (collider : UnshieldedCollider G x m y) :
    cpcDecision table (skeletonOf G) x m y ≠ .nonCollider := fun decided =>
  cpcDecision_nonCollider_sound markov (unshielded_of_collider collider) decided collider.2.2

/-! ## Exact tables -/

private theorem family_avoids {G : DAG n} {x m y : Fin n}
    (triple : unshielded (skeletonOf G) x m y = true) {Y : VertexSet n}
    (family : InFamily (skeletonOf G) x y Y) : Y x = false ∧ Y y = false := by
  obtain ⟨_, _, missing, _⟩ := unshielded_facts triple
  have loop (v : Fin n) : skeletonOf G v v = false := by
    have edge : G.edge v v = false :=
      Bool.eq_false_iff.mpr fun e => Nat.lt_irrefl _ (G.edge_increases v v e)
    simp [skeletonOf, edge]
  have xy : skeletonOf G x y = false := Bool.eq_false_iff.mpr fun h => missing (skeletonOf_iff.mp h)
  have yx : skeletonOf G y x = false := by rw [skeletonOf_symmetric]; exact xy
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro h
  · rcases family with sub | sub
    · have reached := sub x h
      rw [loop] at reached
      cases reached
    · have reached := sub x h
      rw [yx] at reached
      cases reached
  · rcases family with sub | sub
    · have reached := sub y h
      rw [xy] at reached
      cases reached
    · have reached := sub y h
      rw [loop] at reached
      cases reached

private theorem separating_omits_iff {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true) {Y : VertexSet n}
    (sep : Separating table (skeletonOf G) x y Y) : Y m = false ↔ HeadToHead G x m y := by
  obtain ⟨xm, ym, _, distinct⟩ := unshielded_facts triple
  obtain ⟨xOut, yOut⟩ := family_avoids triple sep.1
  exact middle_omitted_iff_headToHead_of_separating _ xm ym distinct xOut yOut
    ((exact x y Y distinct xOut yOut).mp sep.2)

/-- With an exact table an unshielded head-to-head triple of the true
skeleton is decided as a v-structure (Colombo and Maathuis, Theorem 4, for the
conservative rule). -/
theorem cpcDecision_of_exact_collider {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true)
    (collider : HeadToHead G x m y) :
    cpcDecision table (skeletonOf G) x m y = .vStructure := by
  obtain ⟨_, _, missing, distinct⟩ := unshielded_facts triple
  exact cpcDecision_eq_vStructure_iff.mpr ⟨separating_exists (markovTable_of_exact exact)
    distinct missing, fun _ sep => (separating_omits_iff exact triple sep).mpr collider⟩

/-- With an exact table every other unshielded triple of the true skeleton is
decided as a non-collider. -/
theorem cpcDecision_of_exact_nonCollider {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true)
    (notCollider : ¬ HeadToHead G x m y) :
    cpcDecision table (skeletonOf G) x m y = .nonCollider := by
  obtain ⟨_, _, missing, distinct⟩ := unshielded_facts triple
  exact cpcDecision_eq_nonCollider_iff.mpr ⟨separating_exists (markovTable_of_exact exact)
    distinct missing, fun _ sep => Classical.byContradiction fun inside =>
      notCollider ((separating_omits_iff exact triple sep).mp (Bool.eq_false_iff.mpr inside))⟩

theorem cpcDecision_ne_ambiguous_of_exact {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true) :
    cpcDecision table (skeletonOf G) x m y ≠ .ambiguous := by
  by_cases collider : HeadToHead G x m y
  · rw [cpcDecision_of_exact_collider exact triple collider]
    exact fun h => nomatch h
  · rw [cpcDecision_of_exact_nonCollider exact triple collider]
    exact fun h => nomatch h

theorem cpcDecision_vStructure_iff_of_exact {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true) :
    cpcDecision table (skeletonOf G) x m y = .vStructure ↔ UnshieldedCollider G x m y := by
  obtain ⟨_, _, missing, distinct⟩ := unshielded_facts triple
  by_cases collider : HeadToHead G x m y
  · rw [cpcDecision_of_exact_collider exact triple collider]
    exact ⟨fun _ => ⟨distinct, missing, collider⟩, fun _ => rfl⟩
  · rw [cpcDecision_of_exact_nonCollider exact triple collider]
    exact ⟨(fun h => nomatch h), fun h => (collider h.2.2).elim⟩

private theorem stored_omits_iff {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {x m y : Fin n} (triple : unshielded (skeletonOf G) x m y = true) {S : VertexSet n}
    (xOut : S x = false) (yOut : S y = false) (sep : table x y S = true ∨ table y x S = true) :
    S m = false ↔ HeadToHead G x m y := by
  obtain ⟨xm, ym, _, distinct⟩ := unshielded_facts triple
  have separated : ¬ DConnected (Conditioning.ofPredicate G S) x y := by
    rcases sep with sep | sep
    · exact (exact x y S distinct xOut yOut).mp sep
    · exact fun route => (exact y x S distinct.symm yOut xOut).mp sep (dConnected_symm route)
  exact middle_omitted_iff_headToHead_of_separating _ xm ym distinct xOut yOut separated

private theorem pcCollider_iff_of_sepsets {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {s : State n} (skel : s.skeleton = skeletonOf G)
    (stored : ∀ x y, x ≠ y → ¬ Adjacent G x y → ∃ S, s.sepset x y = some S ∧
      S x = false ∧ S y = false ∧ (table x y S = true ∨ table y x S = true))
    (x m y : Fin n) : pcCollider s x m y = true ↔ UnshieldedCollider G x m y := by
  unfold pcCollider
  rw [skel, Bool.and_eq_true]
  constructor
  · rintro ⟨triple, omitted⟩
    obtain ⟨_, _, missing, distinct⟩ := unshielded_facts triple
    obtain ⟨S, h, xOut, yOut, sep⟩ := stored x y distinct missing
    rw [h] at omitted
    have outside : S m = false := by simpa using omitted
    exact ⟨distinct, missing, (stored_omits_iff exact triple xOut yOut sep).mp outside⟩
  · intro collider
    have triple := unshielded_of_collider collider
    obtain ⟨_, _, missing, distinct⟩ := unshielded_facts triple
    obtain ⟨S, h, xOut, yOut, sep⟩ := stored x y distinct missing
    refine ⟨triple, ?_⟩
    rw [h]
    have outside := (stored_omits_iff exact triple xOut yOut sep).mpr collider.2.2
    simp [outside]

/-- With an exact table the rule of PC that reads the stored separating set
finds exactly the unshielded colliders on the output of PC-stable, for every
valid schedule (Colombo and Maathuis, Theorem 2, for the collider step). -/
theorem stableRun_pcCollider_iff {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels)
    (x m y : Fin n) :
    pcCollider (stableRun table σ levels) x m y = true ↔ UnshieldedCollider G x m y := by
  have markov := markovTable_of_exact exact
  have faithful := adjacencyFaithful_of_exact exact
  refine pcCollider_iff_of_sepsets exact
    (stableRun_skeleton_eq_skeletonOf valid markov faithful enough) (fun u v distinct missing => ?_)
    x m y
  have absent : stableSkeleton table levels u v = false := by
    rw [stableSkeleton_eq_skeletonOf markov faithful enough]
    exact Bool.eq_false_iff.mpr fun h => missing (skeletonOf_iff.mp h)
  cases h : (stableRun table σ levels).sepset u v with
  | none =>
    rcases ((stableRun_sepset valid levels).1 u v).mp h with same | present
    · exact (distinct same).elim
    · rw [absent] at present
      cases present
  | some S => exact ⟨S, rfl, stableRun_sepset_separates valid h⟩

/-- The same holds for the original adjacency step with stored separating
sets, for every valid schedule (Spirtes et al. 2000, Theorem 5.1, collider
step, as recalled in Colombo and Maathuis, Theorem 1). -/
theorem liveRun_pcCollider_iff {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels)
    (x m y : Fin n) :
    pcCollider (liveRun table σ levels) x m y = true ↔ UnshieldedCollider G x m y := by
  have markov := markovTable_of_exact exact
  have faithful := adjacencyFaithful_of_exact exact
  have skel := liveRun_skeleton_eq_skeletonOf valid markov faithful enough
  refine pcCollider_iff_of_sepsets exact skel (fun u v distinct missing => ?_) x m y
  have absent : (liveRun table σ levels).skeleton u v = false := by
    rw [skel]
    exact Bool.eq_false_iff.mpr fun h => missing (skeletonOf_iff.mp h)
  cases h : (liveRun table σ levels).sepset u v with
  | none => exact ((liveRun_sepset valid levels).1 u v distinct absent h).elim
  | some S =>
    obtain ⟨_, _, _, _, _, xOut, yOut, sep⟩ := (liveRun_sepset valid levels).2 u v S h
    exact ⟨S, rfl, xOut, yOut, sep⟩

/-! ## Orientation rules and e-patterns -/

/-- Closure of the initial arrows under rules R1–R4 of Meek (1995). The rules
that use an unshielded non-collider use only the triples in `nonCollider`
(Ramsey et al. 2006, remark after S3'). The closure contains every arrow that
a sequential application of the rules can add. -/
inductive Oriented (C : Skeleton n) (nonCollider : Fin n → Fin n → Fin n → Prop)
    (initial : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | base {a b : Fin n} : initial a b → Oriented C nonCollider initial a b
  /-- R1: `a → b - c` with `(a, b, c)` an unshielded non-collider gives `b → c`. -/
  | rule1 {a b c : Fin n} : Oriented C nonCollider initial a b → nonCollider a b c →
      C b c = true → Oriented C nonCollider initial b c
  /-- R2: `a → c → b` and `a - b` give `a → b`. -/
  | rule2 {a b c : Fin n} : Oriented C nonCollider initial a c →
      Oriented C nonCollider initial c b → C a b = true → Oriented C nonCollider initial a b
  /-- R3: `c → b ← d`, `a - b` and the unshielded non-collider `(c, a, d)` give `a → b`. -/
  | rule3 {a b c d : Fin n} : Oriented C nonCollider initial c b →
      Oriented C nonCollider initial d b → nonCollider c a d → C a b = true →
      Oriented C nonCollider initial a b
  /-- R4: `c → d → b` and the unshielded non-collider `(c, a, b)` give `a → b`. -/
  | rule4 {a b c d : Fin n} : Oriented C nonCollider initial c d →
      Oriented C nonCollider initial d b → nonCollider c a b → Oriented C nonCollider initial a b

/-- The rules add only edges of a DAG with the given skeleton when the initial
arrows are edges and the listed non-colliders are adjacent pairs that are not
head-to-head in the DAG. -/
theorem oriented_sound {G : DAG n} {C : Skeleton n} {nonCollider : Fin n → Fin n → Fin n → Prop}
    {initial : Fin n → Fin n → Prop} (skeleton : ∀ x y, C x y = true ↔ Adjacent G x y)
    (nonColliders : ∀ a b c, nonCollider a b c →
      C a b = true ∧ C b c = true ∧ ¬ HeadToHead G a b c)
    (arrows : ∀ a b, initial a b → G.edge a b = true) {a b : Fin n}
    (oriented : Oriented C nonCollider initial a b) : G.edge a b = true := by
  induction oriented with
  | base h => exact arrows _ _ h
  | @rule1 a b c _ nc bc ab =>
    obtain ⟨_, _, notCollider⟩ := nonColliders a b c nc
    rcases (skeleton b c).mp bc with forward | backward
    · exact forward
    · exact (notCollider ⟨ab, backward⟩).elim
  | @rule2 a b c _ _ ab ac cb =>
    rcases (skeleton a b).mp ab with forward | backward
    · exact forward
    · have := G.edge_increases _ _ ac
      have := G.edge_increases _ _ cb
      have := G.edge_increases _ _ backward
      omega
  | @rule3 a b c d _ _ nc ab cb db =>
    obtain ⟨ca, ad, notCollider⟩ := nonColliders c a d nc
    rcases (skeleton a b).mp ab with forward | backward
    · exact forward
    · have rankCB := G.edge_increases _ _ cb
      have rankDB := G.edge_increases _ _ db
      have rankBA := G.edge_increases _ _ backward
      have edgeCA : G.edge c a = true := by
        rcases (skeleton c a).mp ca with e | e
        · exact e
        · have := G.edge_increases _ _ e
          omega
      have edgeDA : G.edge d a = true := by
        rcases (skeleton a d).mp ad with e | e
        · have := G.edge_increases _ _ e
          omega
        · exact e
      exact (notCollider ⟨edgeCA, edgeDA⟩).elim
  | @rule4 a b c d _ _ nc cd db =>
    obtain ⟨ca, ab, notCollider⟩ := nonColliders c a b nc
    rcases (skeleton a b).mp ab with forward | backward
    · exact forward
    · have rankCD := G.edge_increases _ _ cd
      have rankDB := G.edge_increases _ _ db
      have rankBA := G.edge_increases _ _ backward
      have edgeCA : G.edge c a = true := by
        rcases (skeleton c a).mp ca with e | e
        · exact e
        · have := G.edge_increases _ _ e
          omega
      exact (notCollider ⟨edgeCA, backward⟩).elim

/-- Without initial arrows the rules orient nothing. -/
theorem not_oriented_of_no_initial {C : Skeleton n} {nonCollider : Fin n → Fin n → Fin n → Prop}
    {initial : Fin n → Fin n → Prop} (none : ∀ a b, ¬ initial a b) {a b : Fin n} :
    ¬ Oriented C nonCollider initial a b := by
  intro oriented
  induction oriented with
  | base h => exact none _ _ h
  | rule1 _ _ _ ih => exact ih
  | rule2 _ _ _ ih _ => exact ih
  | rule3 _ _ _ _ ih _ => exact ih
  | rule4 _ _ _ ih _ => exact ih

/-- An extended pattern (Ramsey et al. 2006, Section 3): adjacencies, arrows
and marked unshielded triples. -/
structure EPattern (n : Nat) where
  adjacent : Skeleton n
  arrow : Fin n → Fin n → Prop
  marked : Fin n → Fin n → Fin n → Prop

/-- Ramsey et al. 2006, Section 3: a DAG is represented by an e-pattern if it
has the same adjacencies, every arrow of the e-pattern is an edge of the DAG,
and every unshielded collider of the DAG is an unshielded collider or a
marked triple of the e-pattern. -/
structure Represents (P : EPattern n) (G : DAG n) : Prop where
  adjacent_iff : ∀ x y, P.adjacent x y = true ↔ Adjacent G x y
  arrow_sound : ∀ x y, P.arrow x y → G.edge x y = true
  collider_shown : ∀ x m y, UnshieldedCollider G x m y →
    (P.arrow x m ∧ P.arrow y m) ∨ P.marked x m y

/-- The arrows of step S3'(a): both arrows of every triple decided as a
v-structure. -/
def cpcArrows (table : Oracle n) (C : Skeleton n) (u v : Fin n) : Prop :=
  ∃ w, (unshielded C u v w = true ∧ cpcDecision table C u v w = .vStructure) ∨
    (unshielded C w v u = true ∧ cpcDecision table C w v u = .vStructure)

/-- The unshielded triples left as non-colliders by step S3'(b). -/
def cpcNonCollider (table : Oracle n) (C : Skeleton n) (a b c : Fin n) : Prop :=
  unshielded C a b c = true ∧ cpcDecision table C a b c = .nonCollider

/-- The output of CPC on the skeleton `C`: step S3' followed by step S4. -/
def cpcPattern (table : Oracle n) (C : Skeleton n) : EPattern n where
  adjacent := C
  arrow := Oriented C (cpcNonCollider table C) (cpcArrows table C)
  marked x m y := unshielded C x m y = true ∧ cpcDecision table C x m y = .ambiguous

/-- Ramsey et al. 2006, Theorem 1, from the true skeleton on: under the
Markov condition and Adjacency-Faithfulness the e-pattern of CPC represents
the DAG. -/
theorem cpcPattern_represents {G : DAG n} {table : Oracle n} (markov : MarkovTable G table) :
    Represents (cpcPattern table (skeletonOf G)) G where
  adjacent_iff _ _ := skeletonOf_iff
  arrow_sound _ _ oriented := by
    refine oriented_sound (fun _ _ => skeletonOf_iff) (fun a b c nc => ?_) (fun u v h => ?_)
      oriented
    · obtain ⟨triple, decided⟩ := nc
      have facts := unshielded_facts triple
      refine ⟨skeletonOf_iff.mpr facts.1, ?_, cpcDecision_nonCollider_sound markov triple decided⟩
      rw [skeletonOf_symmetric]
      exact skeletonOf_iff.mpr facts.2.1
    · obtain ⟨w, ⟨triple, decided⟩ | ⟨triple, decided⟩⟩ := h
      · exact (cpcDecision_vStructure_sound markov triple decided).2.2.1
      · exact (cpcDecision_vStructure_sound markov triple decided).2.2.2
  collider_shown x m y collider := by
    have triple := unshielded_of_collider collider
    cases decided : cpcDecision table (skeletonOf G) x m y with
    | vStructure =>
      exact .inl ⟨.base ⟨y, .inl ⟨triple, decided⟩⟩, .base ⟨x, .inr ⟨triple, decided⟩⟩⟩
    | nonCollider => exact (cpcDecision_ne_nonCollider markov collider decided).elim
    | ambiguous => exact .inr ⟨triple, decided⟩

/-- Every triple left unmarked as a non-collider is a non-collider of the DAG
(Ramsey et al. 2006, remark after Theorem 1). -/
theorem cpcNonCollider_sound {G : DAG n} {table : Oracle n} (markov : MarkovTable G table)
    {a b c : Fin n} (nc : cpcNonCollider table (skeletonOf G) a b c) : ¬ HeadToHead G a b c :=
  cpcDecision_nonCollider_sound markov nc.1 nc.2

/-- Ramsey et al. 2006, Theorem 1, with PC-stable as step S2. -/
theorem stableRun_cpcPattern_represents {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) :
    Represents (cpcPattern table (stableRun table σ levels).skeleton) G := by
  rw [stableRun_skeleton_eq_skeletonOf valid markov faithful enough]
  exact cpcPattern_represents markov

/-- Ramsey et al. 2006, Theorem 1, with the original adjacency step S2. -/
theorem liveRun_cpcPattern_represents {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (markov : MarkovTable G table) (faithful : AdjacencyFaithful G table)
    {levels : Nat} (enough : n - 1 ≤ levels) :
    Represents (cpcPattern table (liveRun table σ levels).skeleton) G := by
  rw [liveRun_skeleton_eq_skeletonOf valid markov faithful enough]
  exact cpcPattern_represents markov

/-! ## The output of PC -/

/-- The arrows of step S3 of PC: both arrows of every unshielded triple whose
stored separating set omits the middle vertex. -/
def pcArrows (s : State n) (u v : Fin n) : Prop :=
  ∃ w, pcCollider s u v w = true ∨ pcCollider s w v u = true

/-- The unshielded triples that step S3 of PC leaves as non-colliders. -/
def pcNonCollider (s : State n) (a b c : Fin n) : Prop :=
  unshielded s.skeleton a b c = true ∧ pcCollider s a b c = false

/-- The output of PC from the final state of its adjacency step: step S3
followed by step S4. No triple is marked. -/
def pcPattern (s : State n) : EPattern n where
  adjacent := s.skeleton
  arrow := Oriented s.skeleton (pcNonCollider s) (pcArrows s)
  marked _ _ _ := False

theorem unshielded_of_pcCollider {s : State n} {x m y : Fin n}
    (collider : pcCollider s x m y = true) : unshielded s.skeleton x m y = true :=
  ((Bool.and_eq_true _ _).mp collider).1

/-- With an exact table, once the adjacency step has found the skeleton of the
DAG and its stored sets give exactly the unshielded colliders, CPC and PC
return the same pattern. -/
theorem cpcPattern_eq_pcPattern {G : DAG n} {table : Oracle n} (exact : Exact G table)
    {s : State n} (skeleton : s.skeleton = skeletonOf G)
    (colliders : ∀ x m y, pcCollider s x m y = true ↔ UnshieldedCollider G x m y) :
    cpcPattern table s.skeleton = pcPattern s := by
  have agree : ∀ x m y, unshielded s.skeleton x m y = true →
      (cpcDecision table s.skeleton x m y = .vStructure ↔ pcCollider s x m y = true) := by
    intro x m y triple
    rw [skeleton] at triple ⊢
    rw [colliders, cpcDecision_vStructure_iff_of_exact exact triple]
  have decided : ∀ x m y, unshielded s.skeleton x m y = true →
      cpcDecision table s.skeleton x m y ≠ .ambiguous := by
    intro x m y triple
    rw [skeleton] at triple ⊢
    exact cpcDecision_ne_ambiguous_of_exact exact triple
  have arrows : cpcArrows table s.skeleton = pcArrows s := by
    funext u v
    apply propext
    constructor
    · rintro ⟨w, ⟨triple, h⟩ | ⟨triple, h⟩⟩
      · exact ⟨w, .inl ((agree u v w triple).mp h)⟩
      · exact ⟨w, .inr ((agree w v u triple).mp h)⟩
    · rintro ⟨w, h | h⟩
      · have triple := unshielded_of_pcCollider h
        exact ⟨w, .inl ⟨triple, (agree u v w triple).mpr h⟩⟩
      · have triple := unshielded_of_pcCollider h
        exact ⟨w, .inr ⟨triple, (agree w v u triple).mpr h⟩⟩
  have nonColliders : cpcNonCollider table s.skeleton = pcNonCollider s := by
    funext a b c
    apply propext
    constructor
    · rintro ⟨triple, h⟩
      refine ⟨triple, Bool.eq_false_iff.mpr fun collider => ?_⟩
      have := (agree a b c triple).mpr collider
      rw [h] at this
      cases this
    · rintro ⟨triple, notCollider⟩
      refine ⟨triple, ?_⟩
      cases h : cpcDecision table s.skeleton a b c with
      | vStructure =>
        rw [(agree a b c triple).mp h] at notCollider
        cases notCollider
      | nonCollider => rfl
      | ambiguous => exact (decided a b c triple h).elim
  have marks : (fun x m y => unshielded s.skeleton x m y = true ∧
      cpcDecision table s.skeleton x m y = .ambiguous) = fun _ _ _ => False := by
    funext x m y
    exact propext ⟨fun h => decided x m y h.1 h.2, False.elim⟩
  unfold cpcPattern pcPattern
  rw [arrows, nonColliders, marks]

/-- With an exact table, CPC and PC return the same pattern after PC-stable,
for every valid schedule (Ramsey et al. 2006, end of Section 3). -/
theorem stableRun_cpcPattern_eq_pcPattern {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels) :
    cpcPattern table (stableRun table σ levels).skeleton = pcPattern (stableRun table σ levels) :=
  cpcPattern_eq_pcPattern exact (stableRun_skeleton_eq_skeletonOf valid (markovTable_of_exact exact)
    (adjacencyFaithful_of_exact exact) enough) (stableRun_pcCollider_iff valid exact enough)

/-- The same after the original adjacency step. -/
theorem liveRun_cpcPattern_eq_pcPattern {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels) :
    cpcPattern table (liveRun table σ levels).skeleton = pcPattern (liveRun table σ levels) :=
  cpcPattern_eq_pcPattern exact (liveRun_skeleton_eq_skeletonOf valid (markovTable_of_exact exact)
    (adjacencyFaithful_of_exact exact) enough) (liveRun_pcCollider_iff valid exact enough)

/-- With an exact table the pattern of PC represents the DAG, for every valid
schedule of PC-stable. -/
theorem stableRun_pcPattern_represents {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels) :
    Represents (pcPattern (stableRun table σ levels)) G := by
  rw [← stableRun_cpcPattern_eq_pcPattern valid exact enough]
  exact stableRun_cpcPattern_represents valid (markovTable_of_exact exact)
    (adjacencyFaithful_of_exact exact) enough

/-- The same for the original adjacency step. -/
theorem liveRun_pcPattern_represents {G : DAG n} {table : Oracle n} {σ : Schedule n}
    (valid : σ.Valid) (exact : Exact G table) {levels : Nat} (enough : n - 1 ≤ levels) :
    Represents (pcPattern (liveRun table σ levels)) G := by
  rw [← liveRun_cpcPattern_eq_pcPattern valid exact enough]
  exact liveRun_cpcPattern_represents valid (markovTable_of_exact exact)
    (adjacencyFaithful_of_exact exact) enough

end

end OpenCausalScience.Discovery.PCStableOracle
