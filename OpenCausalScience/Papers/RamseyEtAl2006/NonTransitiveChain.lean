module
public import OpenCausalScience.Discovery.PCStableOracle
public import OpenCausalScience.Probability.FiniteGraphoid

/-! # A chain whose causation is not transitive

Ramsey, Zhang and Spirtes, *Adjacency-Faithfulness and Conservative Causal
Inference*, UAI 2006, arXiv:1206.6843 (the posted 8-page PDF carries no version
stamp), [end of Section 2](https://arxiv.org/pdf/1206.6843#page=3) and
[Section 3](https://arxiv.org/pdf/1206.6843#page=4).

The source describes `A → B → C` with `A ⊥ C` and `A ⊥ C | B`. Here `A` and
`C` are binary and `B` has four states, read as a pair `(b₁, b₂)` with
`B = b₁ + 2 b₂`. The bit `b₁` copies `A` and `C` copies `b₂`, each with
probability `3/4`, and `b₂` is uniform and independent of `A`. The finite
distribution is strictly positive on its sixteen joint states. Its singleton
conditional independences are exactly `A ⊥ C` and `A ⊥ C | B`. They satisfy
the Markov condition and Adjacency-Faithfulness for the chain, and no DAG has
them as its exact d-separation table.

For every schedule, PC-stable and the original adjacency step find the
skeleton `A - B - C`. CPC marks `(A, B, C)` as ambiguous, its e-pattern has no
arrows and represents `A → B → C`, `A ← B → C`, `A ← B ← C` and `A → B ← C`,
and the last DAG is not d-separation equivalent to the other three. Both
adjacency steps store the empty set for `(A, C)`, so the collider rule of PC
orients `A → B ← C` and the pattern of PC does not represent the chain.
-/

namespace OpenCausalScience.Papers.RamseyEtAl2006.NonTransitiveChain

open OpenCausalScience.Discovery.PCStable OpenCausalScience.Discovery.PCStableTriples
open OpenCausalScience.Discovery.PCStableOracle
open OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton (Oracle Exact)
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Probability OpenCausalScience.Probability.CI
open OpenCausalScience.Probability.FiniteLaw

@[expose] public section

/-! ## The distribution -/

/-- Values of `A`, `B` and `C`, as the vertices `0`, `1` and `2`. -/
abbrev Assignment := Fin 3 → Fin 4

def joint (a b c : Fin 4) : Assignment :=
  fun v => if v.val = 0 then a else if v.val = 1 then b else c

/-- The sixteen joint states with `A` and `C` binary. -/
def states : List Assignment :=
  [0, 1].flatMap fun a => [0, 1, 2, 3].flatMap fun b => [0, 1].map fun c => joint a b c

/-- Sixty-four times the probability of a joint state: `b₁ = B mod 2` agrees
with `A` with odds `3 : 1`, and `C` agrees with `b₂ = B / 2` with odds `3 : 1`. -/
def cellWeight (ω : Assignment) : Nat :=
  (if (ω 1).val % 2 = (ω 0).val then 3 else 1) * (if (ω 2).val = (ω 1).val / 2 then 3 else 1)

theorem cellWeight_pos (ω : Assignment) : 0 < cellWeight ω := by
  unfold cellWeight
  apply Nat.mul_pos <;> split <;> decide

def chainDistribution : FiniteLaw Assignment where
  atoms := states
  weight ω := (cellWeight ω : Rat) * (1 / 64)
  nonnegative ω _ :=
    Rat.le_of_lt (Rat.mul_pos (Rat.natCast_pos.mpr (cellWeight_pos ω)) (by decide +kernel))

theorem chainDistribution_positive :
    ∀ ω ∈ chainDistribution.atoms, 0 < chainDistribution.weight ω :=
  fun ω _ => Rat.mul_pos (Rat.natCast_pos.mpr (cellWeight_pos ω)) (by decide +kernel)

theorem chainDistribution_normalized : chainDistribution.mass (fun _ => true) = 1 := by
  decide +kernel

theorem states_length : states.length = 16 := by decide +kernel

/-! ## Its singleton conditional independences -/

/-- The product identity of one cell of a stratum. -/
def cellHolds (Z : Mask 3) (x y : Fin 3) (s : Assignment) (a b : Fin 4) : Bool :=
  chainDistribution.mass (andEvent (andEvent (stratum Z s) (valueEvent (· x) a))
      (valueEvent (· y) b)) * chainDistribution.mass (stratum Z s) ==
    chainDistribution.mass (andEvent (stratum Z s) (valueEvent (· x) a)) *
      chainDistribution.mass (andEvent (stratum Z s) (valueEvent (· y) b))

private theorem independent_iff_cells (x y : Fin 3) (Z : Mask 3) :
    chainDistribution.setIndependence (single x) (single y) Z ↔
      ∀ s a b, cellHolds Z x y s a b = true := by
  rw [set_singletons_iff_cell_masses chainDistribution x y Z 0]
  simp only [cellHolds, beq_iff_eq]

private theorem stratum_congr {Z : Mask 3} {s t : Assignment}
    (agree : ∀ v, Z v = true → s v = t v) : stratum Z s = stratum Z t := by
  funext ω
  unfold stratum
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h hv
    rw [← agree v hv]
    exact h hv
  · intro h hv
    rw [agree v hv]
    exact h hv

private theorem cells_of_constant {Z : Mask 3} {m : Fin 3} (only : ∀ v, Z v = true → v = m)
    {x y : Fin 3} (all : ∀ v a b : Fin 4, cellHolds Z x y (fun _ => v) a b = true) :
    ∀ s a b, cellHolds Z x y s a b = true := by
  intro s a b
  have same : stratum Z s = stratum Z (fun _ => s m) :=
    stratum_congr fun v hv => by rw [only v hv]
  unfold cellHolds at all ⊢
  rw [same]
  exact all (s m) a b

private theorem not_cells {Z : Mask 3} {x y : Fin 3}
    (failure : cellHolds Z x y (fun _ => 0) 0 0 = false) :
    ¬ ∀ s a b, cellHolds Z x y s a b = true := fun all => by
  rw [all] at failure
  cases failure

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ v, P v
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨k + 3, h⟩ => absurd h (by omega)

/-- A query set avoiding `x` and `y` is empty or the third vertex. -/
private theorem query_cases {S : Mask 3} {x y m : Fin 3} (hx : S x = false) (hy : S y = false)
    (cover : ∀ v, v = x ∨ v = y ∨ v = m) : S = empty ∨ S = single m := by
  cases hm : S m with
  | false =>
    refine .inl (funext fun v => ?_)
    rcases cover v with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hm
  | true =>
    refine .inr (funext fun v => ?_)
    unfold single
    rcases cover v with rfl | rfl | rfl
    · rw [hx]
      exact (Bool.eq_false_iff.mpr fun h => by rw [beq_iff_eq.mp h, hm] at hx; cases hx).symm
    · rw [hy]
      exact (Bool.eq_false_iff.mpr fun h => by rw [beq_iff_eq.mp h, hm] at hy; cases hy).symm
    · rw [hm, beq_self_eq_true]

/-- The table of the example: `A` and `C` are independent, marginally and
given `B`; all other pairs are dependent. -/
def chainTable : Oracle 3 := fun x y _ =>
  (x.val == 0 && y.val == 2) || (x.val == 2 && y.val == 0)

private theorem empty_only {m : Fin 3} : ∀ v, empty v = true → v = m :=
  fun _ h => by cases h

private theorem single_only {m : Fin 3} : ∀ v, single m v = true → v = m :=
  fun _ h => beq_iff_eq.mp h

/-- The table is the singleton conditional-independence relation of the
distribution on every valid query. -/
theorem chainTable_iff_independent : ∀ (x y : Fin 3) (S : Mask 3), x ≠ y →
    S x = false → S y = false →
    (chainTable x y S = true ↔ chainDistribution.setIndependence (single x) (single y) S) := by
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> intro S distinct xOut yOut <;>
    rw [independent_iff_cells]
  · exact (distinct rfl).elim
  · rcases query_cases (m := 2) xOut yOut (by decide) with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
  · rcases query_cases (m := 1) xOut yOut (by decide) with rfl | rfl
    · exact ⟨fun _ => cells_of_constant (empty_only (m := 1)) (by decide +kernel),
        fun _ => by decide⟩
    · exact ⟨fun _ => cells_of_constant single_only (by decide +kernel), fun _ => by decide⟩
  · rcases query_cases (m := 2) xOut yOut (by decide) with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
  · exact (distinct rfl).elim
  · rcases query_cases (m := 0) xOut yOut (by decide) with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
  · rcases query_cases (m := 1) xOut yOut (by decide) with rfl | rfl
    · exact ⟨fun _ => cells_of_constant (empty_only (m := 1)) (by decide +kernel),
        fun _ => by decide⟩
    · exact ⟨fun _ => cells_of_constant single_only (by decide +kernel), fun _ => by decide⟩
  · rcases query_cases (m := 0) xOut yOut (by decide) with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (not_cells (by decide +kernel) h).elim⟩
  · exact (distinct rfl).elim

/-! ## The chain and its table -/

/-- `A → B → C`. -/
def chain : DAG 3 where
  edge u v := (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)
  rank v := v.val
  edge_increases u v h := by revert u v; decide

/-- `A ← B → C`. -/
def fork : DAG 3 where
  edge u v := (u.val == 1 && v.val == 0) || (u.val == 1 && v.val == 2)
  rank v := if v.val = 1 then 0 else v.val + 1
  edge_increases u v h := by revert u v; decide

/-- `A ← B ← C`. -/
def reversedChain : DAG 3 where
  edge u v := (u.val == 2 && v.val == 1) || (u.val == 1 && v.val == 0)
  rank v := 2 - v.val
  edge_increases u v h := by revert u v; decide

/-- `A → B ← C`. -/
def collider : DAG 3 where
  edge u v := (u.val == 0 && v.val == 1) || (u.val == 2 && v.val == 1)
  rank v := if v.val = 1 then 2 else if v.val = 2 then 1 else 0
  edge_increases u v h := by revert u v; decide

private theorem adjacent_iff_bool {G : DAG 3} {x y : Fin 3} :
    Adjacent G x y ↔ (G.edge x y || G.edge y x) = true := by
  simp [Adjacent]

theorem chainTable_markov : MarkovTable chain chainTable := by
  intro x y S distinct xOut yOut separated
  have cases : ∀ x y : Fin 3, x ≠ y →
      (chain.edge x y || chain.edge y x || chainTable x y (fun _ => false)) = true := by
    decide
  have h := cases x y distinct
  rw [Bool.or_eq_true] at h
  rcases h with adjacent | independent
  · exact (separated (adjacent_dConnected _ (adjacent_iff_bool.mpr adjacent) xOut yOut)).elim
  · exact independent

theorem chainTable_adjacencyFaithful : AdjacencyFaithful chain chainTable := by
  intro x y S adjacent _ _
  have cases : ∀ x y : Fin 3, (chain.edge x y || chain.edge y x) = true →
      chainTable x y (fun _ => false) = false := by
    decide
  exact cases x y (adjacent_iff_bool.mp adjacent)

/-- The independences of the distribution are not faithful to any DAG: no DAG
on the three variables has the table as its exact d-separation table. -/
theorem chainTable_not_exact (G : DAG 3) : ¬ Exact G chainTable := by
  intro exact
  have markov := markovTable_of_exact exact
  have faithful := adjacencyFaithful_of_exact exact
  have adjacentOf {x y : Fin 3} (distinct : x ≠ y) (dependent : ∀ S, chainTable x y S = false) :
      Adjacent G x y := by
    apply Classical.byContradiction
    intro missing
    obtain ⟨Z, sep⟩ := separating_exists markov distinct missing
    have independent := sep.2
    rw [dependent Z] at independent
    cases independent
  have ab : Adjacent G 0 1 := adjacentOf (by decide) fun _ => rfl
  have bc : Adjacent G 1 2 := adjacentOf (by decide) fun _ => rfl
  have ac : ¬ Adjacent G 0 2 := fun adjacent => by
    have := faithful 0 2 empty adjacent rfl rfl
    cases this
  have open0 : ¬ DConnected (Conditioning.ofPredicate G empty) 0 2 :=
    (exact 0 2 empty (by decide) rfl rfl).mp rfl
  have open1 : ¬ DConnected (Conditioning.ofPredicate G (single 1)) 0 2 :=
    (exact 0 2 (single 1) (by decide) rfl rfl).mp rfl
  have headToHead := (middle_omitted_iff_headToHead_of_separating
    (Conditioning.ofPredicate G empty) ab (adjacent_comm.mp bc) (by decide) rfl rfl open0).mp rfl
  have omitted := (middle_omitted_iff_headToHead_of_separating
    (Conditioning.ofPredicate G (single 1)) ab (adjacent_comm.mp bc) (by decide) rfl rfl
    open1).mpr headToHead
  cases omitted

/-! ## What PC-stable, PC and CPC return -/

theorem stableRun_skeleton_eq {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (enough : 2 ≤ levels) : (stableRun chainTable σ levels).skeleton = skeletonOf chain :=
  stableRun_skeleton_eq_skeletonOf valid chainTable_markov chainTable_adjacencyFaithful enough

theorem liveRun_skeleton_eq {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (enough : 2 ≤ levels) : (liveRun chainTable σ levels).skeleton = skeletonOf chain :=
  liveRun_skeleton_eq_skeletonOf valid chainTable_markov chainTable_adjacencyFaithful enough

/-- CPC finds the separating sets `∅` and `{B}` and marks `(A, B, C)`; the
majority rule leaves it ambiguous as well. -/
theorem triple_ambiguous :
    unshielded (skeletonOf chain) 0 1 2 = true ∧
      ((familyList (skeletonOf chain) 0 2).filter (chainTable 0 2)).map toList = [[], [1]] ∧
      cpcDecision chainTable (skeletonOf chain) 0 1 2 = .ambiguous ∧
      mpcDecision chainTable (skeletonOf chain) 0 1 2 = .ambiguous := by
  decide +kernel

private theorem no_vStructure : ∀ u v w : Fin 3,
    (unshielded (skeletonOf chain) u v w &&
      cpcDecision chainTable (skeletonOf chain) u v w == .vStructure) = false := by
  decide +kernel

/-- The e-pattern of CPC on this table has no arrows. -/
theorem cpcPattern_no_arrows (a b : Fin 3) :
    ¬ (cpcPattern chainTable (skeletonOf chain)).arrow a b := by
  apply not_oriented_of_no_initial
  rintro u v ⟨w, ⟨triple, decided⟩ | ⟨triple, decided⟩⟩
  · have := no_vStructure u v w
    rw [triple, decided] at this
    cases this
  · have := no_vStructure w v u
    rw [triple, decided] at this
    cases this

private theorem represents_of_checks (G : DAG 3)
    (adjacent : ∀ x y, skeletonOf chain x y = (G.edge x y || G.edge y x))
    (marks : ∀ x m y : Fin 3, x ≠ y → (G.edge x m && G.edge y m) = true →
      (unshielded (skeletonOf chain) x m y &&
        cpcDecision chainTable (skeletonOf chain) x m y == .ambiguous) = true) :
    Represents (cpcPattern chainTable (skeletonOf chain)) G where
  adjacent_iff x y := by
    change skeletonOf chain x y = true ↔ _
    rw [adjacent, adjacent_iff_bool]
  arrow_sound x y arrow := (cpcPattern_no_arrows x y arrow).elim
  collider_shown x m y collider := by
    have check := marks x m y collider.1 (by simp [collider.2.2.1, collider.2.2.2])
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    exact .inr check

/-- Ramsey et al. 2006, Section 3: the e-pattern `A - B - C` with `(A, B, C)`
marked represents the four DAGs on this skeleton. -/
theorem cpcPattern_represents_four :
    Represents (cpcPattern chainTable (skeletonOf chain)) chain ∧
      Represents (cpcPattern chainTable (skeletonOf chain)) fork ∧
      Represents (cpcPattern chainTable (skeletonOf chain)) reversedChain ∧
      Represents (cpcPattern chainTable (skeletonOf chain)) collider :=
  ⟨represents_of_checks chain (by decide) (by decide +kernel),
    represents_of_checks fork (by decide) (by decide +kernel),
    represents_of_checks reversedChain (by decide) (by decide +kernel),
    represents_of_checks collider (by decide) (by decide +kernel)⟩

/-- Only the last of the four DAGs has the unshielded collider `A → B ← C`, so
it is not d-separation equivalent to the first three. -/
theorem collider_not_equivalent :
    ¬ SameDConnections chain collider ∧ ¬ SameDConnections fork collider ∧
      ¬ SameDConnections reversedChain collider := by
  have colliderHere : UnshieldedCollider collider 0 1 2 :=
    ⟨by decide, by rw [adjacent_iff_bool]; decide, by decide, by decide⟩
  have notEquivalent (G : DAG 3) (missing : (G.edge 0 1 && G.edge 2 1) = false) :
      ¬ SameDConnections G collider := fun equivalent => by
    have here := (sameUnshieldedColliders_of_sameDConnections equivalent 0 1 2).mpr colliderHere
    rw [here.2.2.1, here.2.2.2] at missing
    cases missing
  exact ⟨notEquivalent chain (by decide), notEquivalent fork (by decide),
    notEquivalent reversedChain (by decide)⟩

/-- For every schedule and enough levels, CPC with PC-stable as step S2
returns the e-pattern above. -/
theorem stableRun_cpcPattern_eq {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (enough : 2 ≤ levels) :
    cpcPattern chainTable (stableRun chainTable σ levels).skeleton =
      cpcPattern chainTable (skeletonOf chain) := by
  rw [stableRun_skeleton_eq valid enough]

theorem liveRun_cpcPattern_eq {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (enough : 2 ≤ levels) :
    cpcPattern chainTable (liveRun chainTable σ levels).skeleton =
      cpcPattern chainTable (skeletonOf chain) := by
  rw [liveRun_skeleton_eq valid enough]

/-- Both adjacency steps remove `A - C` at level 0 and store the empty set. -/
theorem pc_stores_empty_set {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (started : 1 ≤ levels) :
    (stableRun chainTable σ levels).sepset 0 2 = some (fun _ => false) ∧
      (liveRun chainTable σ levels).sepset 0 2 = some (fun _ => false) :=
  ⟨stableRun_sepset_of_marginal valid (by decide) rfl started,
    liveRun_sepset_of_marginal valid (by decide) rfl started⟩

/-- The rule of PC orients `A → B ← C` for every schedule of PC-stable. -/
theorem stableRun_pc_orients_collider {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (enough : 2 ≤ levels) : pcCollider (stableRun chainTable σ levels) 0 1 2 = true := by
  unfold pcCollider
  rw [stableRun_skeleton_eq valid enough, (pc_stores_empty_set valid (by omega)).1]
  decide

/-- The rule of PC orients `A → B ← C` for every schedule of the original
adjacency step as well. -/
theorem liveRun_pc_orients_collider {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (enough : 2 ≤ levels) : pcCollider (liveRun chainTable σ levels) 0 1 2 = true := by
  unfold pcCollider
  rw [liveRun_skeleton_eq valid enough, (pc_stores_empty_set valid (by omega)).2]
  decide

/-- That orientation is wrong for the chain. -/
theorem chain_not_collider : ¬ UnshieldedCollider chain 0 1 2 := fun h => by
  have : chain.edge 2 1 = true := h.2.2.2
  cases this

private theorem not_represents_of_collider {s : State 3} (h : pcCollider s 0 1 2 = true) :
    (pcPattern s).arrow 2 1 ∧ ¬ Represents (pcPattern s) chain := by
  have arrow : (pcPattern s).arrow 2 1 := .base ⟨0, .inr h⟩
  refine ⟨arrow, fun represents => ?_⟩
  have edge := represents.arrow_sound 2 1 arrow
  cases edge

/-- Ramsey et al. 2006, Section 2: for every schedule, the output of CPC
represents the chain, while the output of PC contains the arrow `C → B` and
does not represent it. PC is therefore not correct under the Markov condition
and Adjacency-Faithfulness. -/
theorem cpc_represents_chain_and_pc_does_not {σ : Schedule 3} (valid : σ.Valid) {levels : Nat}
    (enough : 2 ≤ levels) :
    Represents (cpcPattern chainTable (liveRun chainTable σ levels).skeleton) chain ∧
      Represents (cpcPattern chainTable (stableRun chainTable σ levels).skeleton) chain ∧
      (pcPattern (liveRun chainTable σ levels)).arrow 2 1 ∧
      ¬ Represents (pcPattern (liveRun chainTable σ levels)) chain ∧
      (pcPattern (stableRun chainTable σ levels)).arrow 2 1 ∧
      ¬ Represents (pcPattern (stableRun chainTable σ levels)) chain := by
  have live := not_represents_of_collider (liveRun_pc_orients_collider valid enough)
  have stable := not_represents_of_collider (stableRun_pc_orients_collider valid enough)
  exact ⟨liveRun_cpcPattern_represents valid chainTable_markov chainTable_adjacencyFaithful enough,
    stableRun_cpcPattern_represents valid chainTable_markov chainTable_adjacencyFaithful enough,
    live.1, live.2, stable.1, stable.2⟩

end

end OpenCausalScience.Papers.RamseyEtAl2006.NonTransitiveChain
