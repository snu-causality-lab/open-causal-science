module
public import OpenCausalScience.Graph.DSeparation
public import OpenCausalScience.Papers.Evans2016.DAGProjection

/-! Functional elimination and deterministic conditioning closure
(Chen and Darwiche, NeurIPS 2024, Definition 9 and Proposition 10).
The closure theorem concerns the graph computation. Preservation of
statistical identifiability under functional projection is a separate result. -/

namespace OpenCausalScience.Papers.ChenDarwiche2024.FunctionalElimination

open Evans2016.MarginalizedDAG Evans2016.MarginalizedDAG.MDAG
open Evans2016.DAGProjection

@[expose] public section

variable {n : Nat}

/-- The eliminated vertex remains an isolated index in the finite carrier.
Only the still-present vertices are retained in the subsequent projection. -/
def eliminate (G : DAG n) (z : Fin n) : DAG n where
  edge u v := (u != z) && (v != z) && (G.edge u v || (G.edge u z && G.edge z v))
  rank := G.rank
  edge_increases u v h := by
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    exact h.2.elim (G.edge_increases u v) fun pair =>
      Nat.lt_trans (G.edge_increases u z pair.1) (G.edge_increases z v pair.2)

theorem eliminate_edge_iff (G : DAG n) (z u v : Fin n) :
    (eliminate G z).edge u v = true ↔
      (u ≠ z ∧ v ≠ z) ∧
        (G.edge u v = true ∨ (G.edge u z = true ∧ G.edge z v = true)) := by
  simp [eliminate]

/-- Two distinct eliminations give the same arrow relation on the original carrier. -/
theorem eliminate_edges_commute (G : DAG n) {a b : Fin n} (distinct : a ≠ b) (u v : Fin n) :
    (eliminate (eliminate G a) b).edge u v = true ↔
      (eliminate (eliminate G b) a).edge u v = true := by
  have reverseDistinct : b ≠ a := distinct.symm
  have noCycle : ¬ (G.edge a b = true ∧ G.edge b a = true) := by
    intro ⟨ab, ba⟩
    have increase := G.edge_increases a b ab
    have decrease := G.edge_increases b a ba
    omega
  simp only [eliminate_edge_iff]
  grind

/-- Definition 12 for an explicitly supplied set of hidden functional vertices. -/
def functionalProjection (G : DAG n) (functional : List (Fin n))
    (observed : VertexSet n) : MDAG n :=
  (ofDAG (functional.foldl eliminate G)).project observed

/-- The least set containing the conditioning set and closed under adding a
functional vertex after every parent is known. -/
inductive Determined (G : DAG n) (functional conditioned : VertexSet n) : Fin n → Prop where
  | conditioned {v} : conditioned v = true → Determined G functional conditioned v
  | functional {v} : functional v = true →
      (∀ p, G.edge p v = true → Determined G functional conditioned p) →
      Determined G functional conditioned v

def closureAt (G : DAG n) (functional conditioned : VertexSet n) : Nat → Fin n → Bool
  | 0, v => conditioned v
  | fuel + 1, v => conditioned v || (functional v &&
      (List.finRange n).all fun p => !G.edge p v || closureAt G functional conditioned fuel p)

theorem closure_at_sound (G : DAG n) (functional conditioned : VertexSet n) :
    ∀ fuel v, closureAt G functional conditioned fuel v = true →
      Determined G functional conditioned v := by
  intro fuel
  induction fuel with
  | zero => exact fun _ h => .conditioned h
  | succ fuel ih =>
    intro v h
    simp only [closureAt, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.not_eq_true'] at h
    rcases h with known | ⟨func, parents⟩
    · exact .conditioned known
    · refine .functional func fun p edge => ?_
      exact ih p ((parents p).resolve_left (by simp [edge]))

theorem closure_at_complete {G : DAG n} {functional conditioned : VertexSet n}
    {v : Fin n} (h : Determined G functional conditioned v) :
    ∀ fuel, G.rank v < fuel → closureAt G functional conditioned fuel v = true := by
  induction h with
  | @conditioned v known =>
    intro fuel _
    cases fuel <;> simp [closureAt, known]
  | @functional v func _ ih =>
    intro fuel bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [closureAt, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
        List.mem_finRange, true_implies, Bool.not_eq_true']
      refine .inr ⟨func, fun p => ?_⟩
      cases edge : G.edge p v with
      | false => exact .inl rfl
      | true =>
        have earlier := G.edge_increases p v edge
        exact .inr (ih p edge fuel (by omega))

/-- The conditioning closure computed with the original DAG's rank bound. -/
def conditioningClosure (G : DAG n) (functional conditioned : VertexSet n) : VertexSet n :=
  fun v => closureAt G functional conditioned (G.rank v + 1) v

theorem conditioning_closure_iff (G : DAG n) (functional conditioned : VertexSet n) (v : Fin n) :
    conditioningClosure G functional conditioned v = true ↔ Determined G functional conditioned v :=
  ⟨closure_at_sound G functional conditioned _ v,
    fun h => closure_at_complete h _ (Nat.lt_succ_self _)⟩

theorem conditioning_closure_contains (G : DAG n) (functional conditioned : VertexSet n)
    (v : Fin n) (h : conditioned v = true) : conditioningClosure G functional conditioned v = true :=
  (conditioning_closure_iff G functional conditioned v).mpr (.conditioned h)

theorem conditioning_closure_closed (G : DAG n) (functional conditioned : VertexSet n)
    (v : Fin n) (marked : functional v = true)
    (parents : ∀ p, G.edge p v = true → conditioningClosure G functional conditioned p = true) :
    conditioningClosure G functional conditioned v = true :=
  (conditioning_closure_iff G functional conditioned v).mpr
    (.functional marked fun p edge => (conditioning_closure_iff G functional conditioned p).mp (parents p edge))

theorem conditioning_closure_least (G : DAG n) (functional conditioned S : VertexSet n)
    (containsGiven : ∀ v, conditioned v = true → S v = true)
    (closed : ∀ v, functional v = true → (∀ p, G.edge p v = true → S p = true) → S v = true)
    (v : Fin n) (mem : conditioningClosure G functional conditioned v = true) : S v = true := by
  have determined := (conditioning_closure_iff G functional conditioned v).mp mem
  clear mem
  induction determined with
  | conditioned h => exact containsGiven _ h
  | functional marked _ ih => exact closed _ marked ih

def drawnDAG (edges : List (Fin n × Fin n))
    (forward : ∀ u v, (u, v) ∈ edges → u.val < v.val) : DAG n where
  edge u v := edges.contains (u, v)
  rank v := v.val
  edge_increases u v h := forward u v (List.contains_iff_mem.mp h)

/-- Figure 2(a) ordered A, B, C, D, E, F, G, H, I. -/
def figure2 : DAG 9 :=
  drawnDAG [(0, 2), (2, 3), (1, 4), (3, 4), (3, 5), (4, 6), (4, 7), (5, 8)] (by decide)

theorem figure2_separation_change :
    let closed := (List.finRange 9).filter <|
      conditioningClosure figure2 (fun v => v == 2 || v == 3) (· == 0)
    closed = [0, 2, 3] ∧ figure2.dSeparated 6 8 [0] = some false ∧
      figure2.dSeparated 6 8 closed = some true := by decide

/-- Figure 3(a) ordered A, B, X, Y. -/
def figure3 : DAG 4 := drawnDAG [(0, 1), (1, 2), (1, 3), (2, 3)] (by decide)

theorem figure3_projection_change :
    let keep : VertexSet 4 := (· != 1)
    let ordinary := (ofDAG figure3).project keep
    let reduced := functionalProjection figure3 [1] keep
    ordinary.Bidirected 2 3 ∧ ¬reduced.Bidirected 2 3 ∧
      reduced.edge 0 2 ∧ reduced.edge 0 3 ∧ reduced.edge 2 3 := by
  dsimp only [functionalProjection, List.foldl]
  decide

/-- Figure 4(a) ordered U1, U2, U3, A, B, D, E, C, X, F, Y. -/
def figure4 : DAG 11 :=
  drawnDAG [(0, 3), (0, 7), (1, 3), (1, 10), (2, 7), (2, 8), (3, 4), (3, 10),
    (4, 5), (4, 6), (5, 7), (5, 9), (6, 10), (7, 8), (8, 9), (9, 10)] (by decide)

def figure4Observed : VertexSet 11 := fun v => v == 3 || v == 4 || 7 ≤ v.val

/-- Figure 4(b) and (c) differ at C ↔ F. The rest of the projected graph
is unchanged. -/
theorem figure4_projection_change :
    let ordinary := (ofDAG figure4).project figure4Observed
    let reduced := functionalProjection figure4 [5, 6] figure4Observed
    (∀ u v, ordinary.edge u v ↔ reduced.edge u v) ∧
      (∀ u v, ordinary.Bidirected u v ↔ reduced.Bidirected u v ∨
        (u = 7 ∧ v = 9) ∨ (u = 9 ∧ v = 7)) := by
  dsimp only [functionalProjection, List.foldl]
  decide

end

end OpenCausalScience.Papers.ChenDarwiche2024.FunctionalElimination
