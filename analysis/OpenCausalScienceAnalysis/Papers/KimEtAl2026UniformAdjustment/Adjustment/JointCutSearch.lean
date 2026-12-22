import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCutDecisions
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCutFrontier
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Materialized terminal and bidirected tables for the hidden-cut loop.
Each legal cut uses one multi-source reachability search. -/

namespace NPAdjustment.JointHiddenCut

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.HiddenTerminalCuts NPAdjustment.JointTerminalCuts
open NPAdjustment.JointOutcomeBoundary (roots root_outside_allowed properBackdoor)
open NPAdjustment.JointConditionI (excluded)
open NPAdjustment.JointBoundaryPaths (rungeColliders)
open scoped NPAdjustment.JointCutDecisions BigOperators

variable {V T : Type}

private abbrev HeadEdge (g : Diagram V) (u v : V) := markedEdge g u true v true

/-- A simple collider path is equivalent to entering the root from a
vertex reached through eligible colliders. Repeated vertices in the
computed reachability walk can be removed. -/
theorem head_path_iff_last {g : Diagram V} {K : V → Prop} {n w : V} (distinct : n ≠ w) :
    (∃ inside, ColliderPath g K n true w true inside) ↔
      ∃ u, Ancestor (fun v t => K t ∧ HeadEdge g v t) n u ∧ HeadEdge g u w := by
  constructor
  · rintro ⟨inside, path⟩
    have walk {s t : V} {i o : Bool} {vs : List V}
        (p : ColliderPath g K s i t o vs) (hi : i = true) (ho : o = true) :
        ∃ u, Ancestor (fun v t => K t ∧ HeadEdge g v t) s u ∧ HeadEdge g u t := by
      induction p with
      | @single x y i o ne edge =>
        subst i
        subst o
        exact ⟨_, .refl _, edge⟩
      | @prepend x u y rest first last _ _ _ edge here _ ih =>
        subst first
        obtain ⟨v, reaches, lastEdge⟩ := ih rfl ho
        exact ⟨v, ancestor_trans (.tail (.refl _) ⟨here, edge⟩) reaches, lastEdge⟩
    exact walk path rfl rfl
  · rintro ⟨u, path, edge⟩
    have expand {u : V} (p : Ancestor (fun v t => K t ∧ HeadEdge g v t) n u) :
        u = n ∨ K u ∧ ∃ vs, ColliderWalk g K n true u true vs := by
      induction p with
      | refl => exact .inl rfl
      | tail _ h ih =>
        rcases ih with rfl | ⟨member, _, walk⟩
        · exact .inr ⟨h.1, [], .single h.2⟩
        · exact .inr ⟨h.1, _, walk.join rfl member (.single h.2)⟩
    have whole : ∃ vs, ColliderWalk g K n true w true vs := by
      rcases expand path with rfl | ⟨member, _, walk⟩
      · exact ⟨[], .single edge⟩
      · exact ⟨_, walk.join rfl member (.single edge)⟩
    obtain ⟨vs, walk⟩ := whole
    obtain ⟨i, o, simple, proof, first, last⟩ := simplify_collider_walk walk distinct
    rw [first rfl, last rfl] at proof
    exact ⟨simple, proof⟩

structure SearchTables (T V : Type) where
  source : T
  target : T
  baseline : Finset (T × T)
  labels : Finset (V × T × T)
  allowed : Finset V
  excluded : Finset V
  colliders : Finset V
  roots : Finset V
  adjacency : Finset (V × V)

variable {obs A : V → Prop} {y : V}
variable [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- Cache a finite relation as a materialized table and reuse its exact
membership decision at all subsequent queries. -/
@[instance_reducible] def cachedRelation (e : V → V → Prop) [DecidableRel e] : DecidableRel e :=
  let table : Finset (V × V) := Finset.univ.filter (fun pair => e pair.1 pair.2)
  fun u v => decidable_of_iff ((u, v) ∈ table) (by simp [table])

def prepare [DecidablePred obs] [DecidablePred A]
    (p : TerminalProblem (Term obs A y) V) [DecidableRel p.baseline] [DecidablePred p.allowed]
    [∀ q, DecidableRel (p.vertexEdges q)]
    (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected] :
    SearchTables (Term obs A y) V := by
  letI : DecidableRel g.directed := cachedRelation g.directed
  letI : DecidableRel g.bidirected := cachedRelation g.bidirected
  letI := JointCutPaths.decidableMarked (properBackdoor g A y)
  exact {
    source := p.treatment
    target := p.outcome
    baseline := Finset.univ.filter (fun e => p.baseline e.1 e.2)
    labels := Finset.univ.filter (fun e => p.vertexEdges e.1 e.2.1 e.2.2)
    allowed := Finset.univ.filter p.allowed
    excluded := Finset.univ.filter (excluded g A y)
    colliders := Finset.univ.filter (rungeColliders g A y)
    roots := Finset.univ.filter (roots g A y)
    adjacency := Finset.univ.filter (fun e => HeadEdge (properBackdoor g A y) e.1 e.2)
  }

def tableCut (d : SearchTables T V) (side : T → Bool) : Prop :=
  side d.source = false ∧ side d.target = true ∧ ∀ e ∈ d.baseline, side e.1 = side e.2

instance (d : SearchTables T V) (side : T → Bool) : Decidable (tableCut d side) := by
  unfold tableCut
  infer_instance

def tableAvailable (d : SearchTables T V) (side : T → Bool) : Finset V :=
  d.allowed \ ((d.labels.filter (fun e => side e.2.1 ≠ side e.2.2)).image Prod.fst)

def advance (d : SearchTables T V) (inside : Finset V) (u v : V) : Prop :=
  v ∈ inside ∧ (u, v) ∈ d.adjacency

instance (d : SearchTables T V) (inside : Finset V) : DecidableRel (advance d inside) :=
  fun u v => inferInstanceAs (Decidable (v ∈ inside ∧ (u, v) ∈ d.adjacency))

/-- Return the cut verdict and its graph-table probe budget. The legal
check scans the baseline slots, each label is checked once, each
frontier round scans its pair table, and the last test scans root pairs. -/
def checkCut (d : SearchTables T V) (side : T → Bool) : Bool × ℕ :=
  if tableCut d side then
    let available := tableAvailable d side
    let reached := JointCutFrontier.scan (advance d (d.colliders ∩ available))
      (d.excluded ∩ available) (Fintype.card V)
    let finish := reached.1 ×ˢ d.roots
    (decide ((finish.filter (fun e => e ∈ d.adjacency)).Nonempty),
      2 + d.baseline.card + d.labels.card + reached.2 + finish.card)
  else (false, 2 + d.baseline.card)

theorem checkCut_probe_bound (d : SearchTables T V) (side : T → Bool) :
    (checkCut d side).2 ≤ 2 + Fintype.card T * Fintype.card T +
      Fintype.card V * (Fintype.card T * Fintype.card T) +
      Fintype.card V * (Fintype.card V * Fintype.card V) + Fintype.card V * Fintype.card V := by
  have base := Finset.card_le_univ d.baseline
  have labels := Finset.card_le_univ d.labels
  simp only [Fintype.card_prod] at base labels
  unfold checkCut
  split
  · dsimp only
    have frontier := JointCutFrontier.scan_probes_le
      (advance d (d.colliders ∩ tableAvailable d side)) (d.excluded ∩ tableAvailable d side) (Fintype.card V)
    have finish : ((JointCutFrontier.scan (advance d (d.colliders ∩ tableAvailable d side))
        (d.excluded ∩ tableAvailable d side) (Fintype.card V)).1 ×ˢ d.roots).card ≤
          Fintype.card V * Fintype.card V := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
    omega
  · dsimp only
    omega

section Compile

variable [DecidablePred obs] [DecidablePred A]
  (p : TerminalProblem (Term obs A y) V) [DecidableRel p.baseline] [DecidablePred p.allowed]
  [∀ q, DecidableRel (p.vertexEdges q)]
  (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected]

theorem available_iff (side : Term obs A y → Bool) (q : V) :
    q ∈ tableAvailable (prepare p g) side ↔ p.available side q := by
  simp only [tableAvailable, Finset.mem_sdiff, prepare, Finset.mem_filter, Finset.mem_univ,
    true_and, TerminalProblem.available, Finset.mem_image]
  constructor
  · rintro ⟨ok, noCross⟩
    refine ⟨ok, ?_⟩
    intro x y edge
    by_contra h
    exact noCross ⟨(q, x, y), ⟨edge, h⟩, rfl⟩
  · rintro ⟨ok, constant⟩
    refine ⟨ok, ?_⟩
    rintro ⟨⟨v, x, y⟩, ⟨label, cross⟩, rfl⟩
    exact cross (constant label)

/-- The table computation gives exactly the checked predicate of a
legal cut and a path witnessing a violation. -/
theorem checkCut_iff (side : Term obs A y → Bool) :
    (checkCut (prepare p g) side).1 = true ↔ ViolationAt p g side := by
  classical
  let d := prepare p g
  let available := tableAvailable d side
  let inside := d.colliders ∩ available
  let starts := d.excluded ∩ available
  let reached := (JointCutFrontier.scan (advance d inside) starts (Fintype.card V)).1
  have cutEq : tableCut d side ↔ p.hiddenCut side := by
    unfold d prepare tableCut TerminalProblem.hiddenCut ConstantOn
    simp
  have can (q : V) : candidates p g side q ↔ p.available side q ∧
      (excluded g A y q ∨ rungeColliders g A y q) := p.cutCandidates_iff_available _ _ _ _
  have startsEq (n : V) : n ∈ starts ↔ excluded g A y n ∧ candidates p g side n := by
    change n ∈ (prepare p g).excluded ∩ tableAvailable (prepare p g) side ↔ _
    rw [Finset.mem_inter, available_iff, can]
    simp only [prepare, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have innerEq (v : V) : v ∈ inside ↔ rungeColliders g A y v ∧ candidates p g side v := by
    change v ∈ (prepare p g).colliders ∩ tableAvailable (prepare p g) side ↔ _
    rw [Finset.mem_inter, available_iff, can]
    simp only [prepare, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have adj (u v : V) : (u, v) ∈ d.adjacency ↔ HeadEdge (properBackdoor g A y) u v := by
    simp [d, prepare]
  have target (v : V) : v ∈ d.roots ↔ roots g A y v := by simp [d, prepare]
  have transitionEq : advance d inside = fun u v =>
      (rungeColliders g A y v ∧ candidates p g side v) ∧ HeadEdge (properBackdoor g A y) u v := by
    funext u v
    exact propext (and_congr (innerEq v) (adj u v))
  have simple (a w : V) (ha : excluded g A y a) (hw : roots g A y w) : a ≠ w :=
    fun same => root_outside_allowed hw (same ▸ ha.1)
  unfold checkCut
  by_cases legal : tableCut d side
  · rw [ite_eq_left legal]
    change decide (((reached ×ˢ d.roots).filter (fun edge => edge ∈ d.adjacency)).Nonempty) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, w⟩, found⟩
      obtain ⟨whereU, next⟩ := Finset.mem_filter.mp found
      obtain ⟨reachU, rootW⟩ := Finset.mem_product.mp whereU
      obtain ⟨n, start, path⟩ := (JointCutFrontier.scan_iff _ _ _).mp reachU
      obtain ⟨hn, chosen⟩ := (startsEq n).mp start
      have hw := (target w).mp rootW
      rw [transitionEq] at path
      obtain ⟨len, exactPath⟩ := (head_path_iff_last (simple n w hn hw)).mpr ⟨u, path, (adj u w).mp next⟩
      exact ⟨cutEq.mp legal, n, w, len, hn, hw, chosen, exactPath⟩
    · rintro ⟨_, n, w, len, hn, hw, chosen, exactPath⟩
      obtain ⟨u, path, next⟩ := (head_path_iff_last (simple n w hn hw)).mp ⟨len, exactPath⟩
      rw [← transitionEq] at path
      have reachU : u ∈ reached :=
        (JointCutFrontier.scan_iff _ _ _).mpr ⟨n, (startsEq n).mpr ⟨hn, chosen⟩, path⟩
      exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨reachU, (target w).mpr hw⟩,
        (adj u w).mpr next⟩⟩
  · rw [ite_eq_right legal]
    exact ⟨by simp, fun h => (legal (cutEq.mpr h.1)).elim⟩

end Compile

end NPAdjustment.JointHiddenCut

#print axioms NPAdjustment.JointHiddenCut.checkCut_iff
#print axioms NPAdjustment.JointHiddenCut.checkCut_probe_bound
