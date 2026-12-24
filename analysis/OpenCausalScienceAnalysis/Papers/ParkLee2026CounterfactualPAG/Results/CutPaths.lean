import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutPeel

/-!
# From simplicial elimination to the realizable table of CUT-REDUCE

We first shorten an undirected walk to a directed path. Then we relate
the greedy test on segments to the expanded supplier trace in CutSequence.
We allow either single supplier edges or segments that use one consistent
choice of normalized response at each vertex.
-/

namespace Mec.CtfMec.CutPaths
open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection Mec.CtfMec.CutSequence Mec.CtfMec.CutPeel

section Paths
variable {V : Type} {E : V → V → Prop} {r : V → ℕ} {x y z : V} {p : V → Prop}

def forward (E : V → V → Prop) (r : V → ℕ) (x y : V) := E x y ∧ r y < r x

/-- If the last edge points backward, its two sources are parents of the
same vertex. They coincide or are adjacent, so we can drop that vertex. -/
theorem extend_walk (ord : Perfect E ∅ r) (symm : ∀ a b, E a b → E b a)
    (path : Walk (forward E r) p x y) (edge : E y z) (late : r z < r x) (good : p z) :
    Walk (forward E r) p x z := by
  induction path with
  | start => exact .snoc .start ⟨edge, late⟩ good
  | @snoc u v prev step ok ih =>
    rcases lt_trichotomy (r z) (r v) with lt | eq | gt
    · exact .snoc (.snoc prev step ok) ⟨edge, lt⟩ good
    · rw [ord.inj eq]
      exact .snoc prev step ok
    · by_cases same : u = z
      · rw [← same]
        exact prev
      exact ih (ord.clique v u z (by simp) (by simp) (by simp) step.2 gt step.1
        (symm _ _ edge) same)

theorem direct_walk (ord : Perfect E ∅ r) (symm : ∀ a b, E a b → E b a)
    (path : Walk E (fun v => (v ∈ (∅ : Set V) ∨ r v < r x) ∧ p v) x y) :
    Walk (forward E r) p x y := by
  induction path with
  | start => exact .start
  | snoc _ edge hv ih =>
    exact extend_walk ord symm ih edge (hv.1.resolve_left (by simp)) hv.2

theorem walk_end (path : Walk E p x y) : x = y ∨ p y := by
  cases path with
  | start => exact .inl rfl
  | snoc _ _ ok => exact .inr ok

end Paths

variable {n : ℕ} {I B D : Type} {X : Fin n → Type} {q : Query I B X}
  {s : Plan q} {H : D → Parents n} {E : Fin n → Fin n → Prop} {b : B}
  {K : Parents n} {r : Fin n → ℕ} {P : Finset (Fin n)}
  {seen : I → Prop} {a i j : I} {ts : List (Segment (Fin n))}

/-- Representation of the directed part of one completion in one bucket. -/
def Represents (q : Query I B X) (b : B) (E : Fin n → Fin n → Prop)
    (K : Parents n) (r : Fin n → ℕ) : Prop :=
  ∀ u v, q.bucket u = b → q.bucket v = b → (u ∈ K v ↔ forward E r u v)

/-- E is the graph induced by one bucket. Vertices outside are isolated.
The two representation directions isolate the graph extension theorem. -/
structure Graph (q : Query I B X) (H : D → Parents n) (b : B)
    (E : Fin n → Fin n → Prop) : Prop where
  symm : ∀ u v, E u v → E v u
  noloop : ∀ u, ¬ E u u
  internal : ∀ u v, E u v → q.bucket u = b ∧ q.bucket v = b
  seed : ∃ r, Perfect E ∅ r
  project : ∀ d, ∃ r, Perfect E ∅ r ∧ Represents q b E (H d) r
  extend : ∀ r, Perfect E ∅ r → ∃ d, Represents q b E (H d) r

/-- A common assignment for a compressed segment. The normalized response
at a vertex may also be its nested intervention supplier at the source.
Only the neighborhood reachable from the starting vertex is used. -/
def Coded (q : Query I B X) (s : Plan q) (E : Fin n → Fin n → Prop)
    (i j : I) (omitSet : Set (Fin n)) : Prop :=
  ∃ atV : Fin n → I, atV (q.owner i) = i ∧ atV (q.owner j) = j ∧
    ∀ u v, Walk E (fun w => w ∉ omitSet) (q.owner i) u → E u v →
      v ∉ omitSet → v ≠ q.owner i →
      q.owner (atV u) = u ∧ q.owner (atV v) = v ∧ Supplies q s (atV u) (atV v)

/-- Append segments from source to destination. They are prepended to
the list because elimination processes the last segment first. -/
inductive Route (q : Query I B X) (s : Plan q) (E : Fin n → Fin n → Prop)
    (a : I) : I → List (Segment (Fin n)) → Prop
  | beginAt : Route q s E a a []
  | step {i j : I} {ts : List (Segment (Fin n))} (omitSet : Set (Fin n)) : Route q s E a i ts →
      (E (q.owner i) (q.owner j) ∧ Supplies q s i j ∨ Coded q s E i j omitSet) →
      Route q s E a j (⟨q.owner i, q.owner j, omitSet⟩ :: ts)

/-- Turn an oriented segment into a proof that the source can reach an exit. -/
theorem coded_trace (graph : Graph q H b E) (rep : Represents q b E K r)
    {omitSet : Set (Fin n)} (code : Coded q s E i j omitSet)
    (path : Walk (forward E r) (fun w => w ∉ omitSet) (q.owner i) (q.owner j))
    (hj : Trace q s H seen K j) : Trace q s H seen K i := by
  obtain ⟨atV, start, stop, jump⟩ := code
  have go : ∀ v, Walk (forward E r) (fun w => w ∉ omitSet) (q.owner i) v →
      Walk E (fun w => w ∉ omitSet) (q.owner i) v ∧ r v ≤ r (q.owner i) ∧
      (Trace q s H seen K (atV v) → Trace q s H seen K i) := by
    intro v hv
    induction hv with
    | start => exact ⟨.start, le_rfl, by rw [start]; exact id⟩
    | @snoc u v _ edge ok ih =>
      have lt := lt_of_lt_of_le edge.2 ih.2.1
      refine ⟨.snoc ih.1 edge.1 ok, le_of_lt lt, ?_⟩
      intro h
      apply ih.2.2
      by_cases exit : ExitAt q s H seen (atV u)
      · exact .stop exit
      obtain ⟨hu, hv, supply⟩ := jump u v ih.1 edge.1 ok
        (fun eq => (ne_of_lt lt) (congrArg r eq))
      obtain ⟨bu, bv⟩ := graph.internal _ _ edge.1
      refine .hop exit supply ?_ ?_ h
      · unfold block
        rw [hu, hv, bu, bv]
      · rw [hu, hv]
        exact (rep _ _ bu bv).mpr edge
  exact (go _ path).2.2 (by rw [stop]; exact hj)

theorem route_trace (graph : Graph q H b E) (rep : Represents q b E K r)
    (ord : Perfect E ∅ r) (route : Route q s E a j ts)
    (fits : Fits E (P : Set (Fin n)) ∅ r ts) (hj : Trace q s H seen K j) :
    Trace q s H seen K a := by
  induction route with
  | beginAt => exact hj
  | @step i j ts omitSet _ link ih =>
    rw [Fits] at fits
    apply ih fits.2.2
    rcases link with ⟨edge, supply⟩ | code
    · by_cases exit : ExitAt q s H seen i
      · exact .stop exit
      obtain ⟨bi, bj⟩ := graph.internal _ _ edge
      refine .hop exit supply (bi.trans bj.symm) ((rep _ _ bi bj).mpr ⟨edge, ?_⟩) hj
      have path : Walk E (fun v => (v ∈ (∅ : Set (Fin n)) ∨ r v < r (q.owner i)) ∧
          v ∉ omitSet) (q.owner i) (q.owner j) := fits.2.1
      rcases walk_end path with eq | ok
      · exact (graph.noloop _ (eq ▸ edge)).elim
      · exact ok.1.resolve_left (by simp)
    · exact coded_trace graph rep code (direct_walk ord graph.symm fits.2.1) hj

theorem route_first (route : Route q s E a j ts)
    (fits : Fits E (P : Set (Fin n)) ∅ r ts) :
    (ts = [] ∧ a = j) ∨ ∀ v ∈ P, r (q.owner a) < r v := by
  induction route with
  | beginAt => exact .inl ⟨rfl, rfl⟩
  | @step i j ts omitSet _ _ ih =>
    rw [Fits] at fits
    right
    rcases ih fits.2.2 with ⟨eq, same⟩ | prev
    · subst ts
      subst i
      exact fun v hv => fits.1 v (by rw [lock]; exact hv)
    · exact prev

/-- A supplier trace always admits the expanded route in which every
segment is one edge. No assumption about compressed syntax is used. -/
theorem get_route (rep : Represents q b E K r) (path : Trace q s H seen K i)
    (bi : block q i = b) (route : Route q s E a i ts)
    (fits : Fits E (P : Set (Fin n)) ∅ r ts)
    (before : ∀ v ∈ lock (P : Set (Fin n)) ts, r (q.owner i) < r v) :
    ∃ j us, ExitAt q s H seen j ∧ Route q s E a j us ∧ Fits E (P : Set (Fin n)) ∅ r us := by
  induction path generalizing ts with
  | stop exit => exact ⟨_, _, exit, route, fits⟩
  | @hop i j _ supply same edge _ ih =>
    have bj := same.symm.trans bi
    obtain ⟨adj, lt⟩ := (rep _ _ bi bj).mp edge
    refine ih bj (route.step ∅ (.inl ⟨adj, supply⟩)) ?_ ?_
    · rw [Fits]
      exact ⟨before, .snoc .start adj ⟨.inr lt, by simp⟩, fits⟩
    · rw [lock]
      rintro v (eq | hv)
      · rw [eq]
        exact lt
      · exact lt_trans lt (before v hv)

/-- The first two exits, or a successful sequence. The query includes
only eligible incoming constraints P, expressed by the caller below. -/
def Search (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (E : Fin n → Fin n → Prop) (seen : I → Prop) (i : I) (P : Finset (Fin n)) : Prop :=
  ExitAt q s H seen i ∨
  ∃ j ts, ts ≠ [] ∧ ExitAt q s H seen j ∧ Route q s E i j ts ∧ Pass E (P : Set (Fin n)) ∅ ts

/-- Existence of a perfect orientation having all required incoming edges
is needed for a zero-length path only. For an empty P this is automatic
given any completion. -/
theorem Graph.search_iff (graph : Graph q H (block q i) E)
    (allowed : ∃ d, P ⊆ H d (q.owner i)) (near : ∀ v ∈ P, E v (q.owner i)) :
    Search q s H E seen i P ↔ LocalTest q s H seen i P := by
  constructor
  · rintro (exit | ⟨j, ts, nonempty, exit, route, check⟩)
    · obtain ⟨d, hp⟩ := allowed
      exact ⟨H d, ⟨d, fun _ _ => rfl⟩, hp, .stop exit⟩
    · obtain ⟨r, ord, fits⟩ := pass_sound graph.seed check
      obtain ⟨d, rep⟩ := graph.extend r ord
      refine ⟨H d, ⟨d, fun _ _ => rfl⟩, ?_,
        route_trace graph rep ord route fits (.stop exit)⟩
      have first := (route_first route fits).resolve_left (fun h => nonempty h.1)
      intro v hv
      have edge := near v hv
      obtain ⟨vb, ib⟩ := graph.internal _ _ edge
      exact (rep _ _ vb ib).mpr ⟨edge, first _ hv⟩
  · rintro ⟨K, ⟨d, same⟩, hp, path⟩
    obtain ⟨r, ord, rep⟩ := graph.project d
    have rk : Represents q (block q i) E K r := by
      intro u v hu hv
      rw [same v hv]
      exact rep u v hu hv
    have before : ∀ v ∈ lock (P : Set (Fin n)) [], r (q.owner i) < r v := by
      rw [lock]
      intro v hv
      obtain ⟨vb, ib⟩ := graph.internal _ _ (near v hv)
      exact ((rk _ _ vb ib).mp (hp hv)).2
    obtain ⟨j, ts, exit, route, fits⟩ := get_route rk path rfl
      (Route.beginAt (a := i)) (by rw [Fits]; trivial) before
    by_cases empty : ts = []
    · subst ts
      cases route with
      | beginAt => exact .inl exit
    · exact .inr ⟨_, _, empty, exit, route,
        pass_complete graph.noloop ord fits (fun _ _ h => h)⟩

theorem Graph.realizable {rank : B → ℕ} (graph : Graph q H (block q i) E)
    (layout : Layout q H rank) (allowed : ∃ d, P ⊆ H d (q.owner i))
    (near : ∀ v ∈ P, E v (q.owner i)) :
    Search q s H E (stage q s H (rank (block q i))) i P ↔
      ∃ d, Live q s (H d) i ∧ P ⊆ H d (q.owner i) :=
  (graph.search_iff allowed near).trans (layout.test_iff s i P)

end Mec.CtfMec.CutPaths
#print axioms Mec.CtfMec.CutPaths.extend_walk
#print axioms Mec.CtfMec.CutPaths.direct_walk
#print axioms Mec.CtfMec.CutPaths.walk_end
#print axioms Mec.CtfMec.CutPaths.coded_trace
#print axioms Mec.CtfMec.CutPaths.route_trace
#print axioms Mec.CtfMec.CutPaths.route_first
#print axioms Mec.CtfMec.CutPaths.get_route
#print axioms Mec.CtfMec.CutPaths.Graph.search_iff
#print axioms Mec.CtfMec.CutPaths.Graph.realizable
