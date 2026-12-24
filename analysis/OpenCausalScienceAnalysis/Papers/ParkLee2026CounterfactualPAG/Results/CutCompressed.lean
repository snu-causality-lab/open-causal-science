import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutPaths

/-!
# Checking the compressed sequences in line 5

Each segment is indexed by the response at its destination. The local
normalization hypotheses refer to just one edge at a time. No hypothesis
about a full path or an accepted candidate is needed.
-/

namespace Mec.CtfMec.CutCompressed
open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection Mec.CtfMec.CutSequence
open Mec.CtfMec.CutPeel Mec.CtfMec.CutPaths

variable {n : ℕ} {I B D : Type} {X : Fin n → Type} {q : Query I B X}
  {s : Plan q} {H : D → Parents n} {E : Fin n → Fin n → Prop} {b : B}
  {K : Parents n} {r : Fin n → ℕ} {P : Finset (Fin n)}
  {seen : I → Prop} {i j : I} {ts us : List (Segment (Fin n))}

/-- 'same j k' means k is the normalized response for its vertex under
the intervention of j, with that vertex left free. 'nested j i' means
the intervention of j assigns the value of i at its source vertex. -/
structure Labels (I : Type) (n : ℕ) where
  same : I → I → Prop
  nested : I → I → Prop
  omitSet : I → Set (Fin n)

variable {L : Labels I n}

/-- Local PAST and MERGE requirements on the induced graph. -/
structure Normal (q : Query I B X) (s : Plan q) (E : Fin n → Fin n → Prop)
    (L : Labels I n) : Prop where
  self : ∀ j, L.same j j
  active : ∀ j k, L.same j k → q.owner k ∉ L.omitSet j
  /-- Pull a free input back one edge to its normalized response. -/
  pull : ∀ j k u, L.same j k → E u (q.owner k) → u ∉ L.omitSet j →
    ∃ i, q.owner i = u ∧ L.same j i ∧ Supplies q s i k
  /-- A designated source under this assignment supplies a neighbor. -/
  input : ∀ j k i, L.same j k → E (q.owner i) (q.owner k) →
    L.nested j i ∨ L.same j i → Supplies q s i k
  /-- Consistency rewiring can introduce a third kind of source only
  when that source is queried. -/
  classify : ∀ j k i, L.same j k → E (q.owner i) (q.owner k) →
    Supplies q s i k → ¬ q.queried i → L.same j i ∨ L.nested j i

def seg (q : Query I B X) (L : Labels I n) (i j : I) : Segment (Fin n) :=
  ⟨q.owner i, q.owner j, L.omitSet j⟩

/-- The accumulator ts stores the segments already chosen in reverse.
At the first step either kind of source is allowed. At every subsequent
step the preceding response must supply an intervention value. -/
inductive Candidate (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (seen : I → Prop) (L : Labels I n) :
    Bool → I → List (Segment (Fin n)) → List (Segment (Fin n)) → Prop
  | stop {strict : Bool} {i : I} {ts : List (Segment (Fin n))} : ExitAt q s H seen i → Candidate q s H seen L strict i ts ts
  | step {strict : Bool} {i j : I} {ts us : List (Segment (Fin n))} : ¬ ExitAt q s H seen i → q.owner i ≠ q.owner j →
      (L.nested j i ∨ strict = false ∧ L.same j i) →
      Candidate q s H seen L true j (seg q L i j :: ts) us →
      Candidate q s H seen L strict i ts us

def Test (q : Query I B X) (s : Plan q) (H : D → Parents n) (E : Fin n → Fin n → Prop)
    (seen : I → Prop) (L : Labels I n) (i : I) (P : Finset (Fin n)) : Prop :=
  ∃ us, Candidate q s H seen L false i [] us ∧ Pass E (P : Set (Fin n)) ∅ us

/-- Traverse a directed segment backward from a normalized response.
An intermediate queried response can terminate the trace early. -/
theorem Normal.follow (norm : Normal q s E L) (graph : Graph q H b E)
    (rep : Represents q b E K r) (source : L.nested j i ∨ L.same j i)
    (diff : q.owner i ≠ q.owner j)
    (path : Walk (forward E r) (fun v => v ∉ L.omitSet j) (q.owner i) (q.owner j))
    (endpt : Trace q s H seen K j) : Trace q s H seen K i := by
  have go : ∀ v, Walk (forward E r) (fun v => v ∉ L.omitSet j) (q.owner i) v →
      ∀ k, q.owner k = v → L.same j k → v ≠ q.owner i →
      Trace q s H seen K k → Trace q s H seen K i := by
    intro v hv
    induction hv with
    | start => exact fun _ _ _ bad => (bad rfl).elim
    | @snoc u v prev edge _ ih =>
      intro k hk same _ h
      subst v
      obtain ⟨bu, bv⟩ := graph.internal _ _ edge.1
      have incoming := (rep _ _ bu bv).mpr edge
      by_cases first : u = q.owner i
      · subst u
        by_cases exit : ExitAt q s H seen i
        · exact .stop exit
        exact .hop exit (norm.input _ _ _ same edge.1 source) (bu.trans bv.symm) incoming h
      have free := (walk_end prev).resolve_left (Ne.symm first)
      obtain ⟨a, ha, sa, supply⟩ := norm.pull j k u same edge.1 free
      apply ih a ha sa first
      by_cases exit : ExitAt q s H seen a
      · exact .stop exit
      subst u
      exact .hop exit supply (bu.trans bv.symm) incoming h
  exact go _ path j rfl (norm.self j) (Ne.symm diff) endpt

theorem Candidate.sound {strict : Bool} (norm : Normal q s E L) (graph : Graph q H b E)
    (rep : Represents q b E K r) (ord : Perfect E ∅ r)
    (cand : Candidate q s H seen L strict i ts us)
    (fits : Fits E (P : Set (Fin n)) ∅ r us) :
    Fits E (P : Set (Fin n)) ∅ r ts ∧ Trace q s H seen K i ∧
      (ExitAt q s H seen i ∨ ∀ v ∈ lock (P : Set (Fin n)) ts, r (q.owner i) < r v) := by
  induction cand with
  | stop h => exact ⟨fits, .stop h, .inl h⟩
  | @step strict i j ts us _ diff source _ ih =>
    obtain ⟨order, hj, _⟩ := ih fits
    rw [Fits] at order
    have link : L.nested j i ∨ L.same j i := source.imp_right And.right
    refine ⟨order.2.2, norm.follow graph rep link diff ?_ hj, .inr order.1⟩
    exact direct_walk ord graph.symm order.2.1

/-- Add an incoming edge to a path under one assignment. -/
theorem prepend {u v w : Fin n} {good : Fin n → Prop}
    (path : Walk (forward E r) good v w) (edge : forward E r u v) (ok : good v) :
    Walk (forward E r) good u w := by
  induction path with
  | start => exact .snoc .start edge ok
  | snoc _ e hv ih => exact .snoc ih e hv

theorem after_start {u v : Fin n} {good : Fin n → Prop}
    (path : Walk (forward E r) good u v) :
    r v ≤ r u ∧ Walk E (fun w => (w ∈ (∅ : Set (Fin n)) ∨ r w < r u) ∧ good w) u v := by
  induction path with
  | start => exact ⟨le_rfl, .start⟩
  | snoc _ e hv ih =>
    have lt := lt_of_lt_of_le e.2 ih.1
    exact ⟨le_of_lt lt, .snoc ih.2 e.1 ⟨.inr lt, hv⟩⟩

/-- The suffix beginning at i can be checked after any already checked
prefix ending before i. Its first supplier must be nested if strict. -/
def Suffix (q : Query I B X) (s : Plan q) (H : D → Parents n) (E : Fin n → Fin n → Prop)
    (seen : I → Prop) (L : Labels I n) (P : Finset (Fin n)) (r : Fin n → ℕ)
    (strict : Bool) (i : I) : Prop :=
  ∀ ts, Fits E (P : Set (Fin n)) ∅ r ts →
    (∀ v ∈ lock (P : Set (Fin n)) ts, r (q.owner i) < r v) →
      ∃ us, Candidate q s H seen L strict i ts us ∧ Fits E (P : Set (Fin n)) ∅ r us

theorem Suffix.add {strict : Bool} (rest : Suffix q s H E seen L P r true j)
    (notExit : ¬ ExitAt q s H seen i)
    (source : L.nested j i ∨ strict = false ∧ L.same j i)
    (lt : r (q.owner j) < r (q.owner i))
    (path : Walk (forward E r) (fun v => v ∉ L.omitSet j) (q.owner i) (q.owner j)) :
    Suffix q s H E seen L P r strict i := by
  intro ts fits before
  have ok : Fits E (P : Set (Fin n)) ∅ r (seg q L i j :: ts) := by
    rw [Fits]
    exact ⟨before, (after_start path).2, fits⟩
  have lower : ∀ v ∈ lock (P : Set (Fin n)) (seg q L i j :: ts), r (q.owner j) < r v := by
    rw [lock]
    rintro v (eq | hv)
    · rw [eq]
      exact lt
    · exact lt_trans lt (before _ hv)
  obtain ⟨us, cand, good⟩ := rest _ ok lower
  exact ⟨us, .step notExit (fun eq => (ne_of_lt lt) (congrArg r eq.symm)) source cand, good⟩

theorem Candidate.first (cand : Candidate q s H seen L true i ts us) :
    Candidate q s H seen L false i ts us := by
  cases cand with
  | stop exit => exact .stop exit
  | step exit diff source rest =>
    exact .step exit diff (.inl (source.resolve_right (by simp))) rest

/-- Follow the supplier path backward. As long as an edge comes from
PAST, extend the open segment. A nested edge closes the segment. -/
theorem Normal.compress (norm : Normal q s E L) (rep : Represents q b E K r)
    (path : Trace q s H seen K i) (bi : block q i = b) (P : Finset (Fin n)) :
    ∃ j, L.same j i ∧ (i = j ∨ r (q.owner j) < r (q.owner i)) ∧
      Walk (forward E r) (fun v => v ∉ L.omitSet j) (q.owner i) (q.owner j) ∧
      Suffix q s H E seen L P r true j := by
  induction path with
  | @stop i exit =>
    refine ⟨i, norm.self i, .inl rfl, .start, ?_⟩
    exact fun ts fits _ => ⟨ts, .stop exit, fits⟩
  | @hop i k notExit supply same edge _ ih =>
    have bk := same.symm.trans bi
    obtain ⟨j, label, _, walk, suffix⟩ := ih bk
    have step := (rep _ _ bi bk).mp edge
    have lt := lt_of_le_of_lt (after_start walk).1 step.2
    have longer := prepend walk step (norm.active _ _ label)
    rcases norm.classify j k i label step.1 supply (fun h => notExit (.inl h)) with free | nested
    · exact ⟨j, free, .inr lt, longer, suffix⟩
    · exact ⟨i, norm.self i, .inl rfl, .start,
        suffix.add notExit (.inl nested) lt longer⟩

theorem Normal.complete (norm : Normal q s E L) (rep : Represents q b E K r)
    (path : Trace q s H seen K i) (bi : block q i = b)
    (before : ∀ v ∈ P, r (q.owner i) < r v) :
    ∃ us, Candidate q s H seen L false i [] us ∧ Fits E (P : Set (Fin n)) ∅ r us := by
  obtain ⟨j, label, order, walk, suffix⟩ := norm.compress rep path bi P
  have low : ∀ v ∈ lock (P : Set (Fin n)) [], r (q.owner i) < r v := by
    rw [lock]
    exact before
  rcases order with eq | lt
  · subst j
    obtain ⟨us, cand, fits⟩ := suffix [] (by rw [Fits]; trivial) low
    exact ⟨us, cand.first, fits⟩
  · by_cases exit : ExitAt q s H seen i
    · exact ⟨[], .stop exit, by rw [Fits]; trivial⟩
    exact suffix.add (strict := false) exit (.inr ⟨rfl, label⟩) lt walk []
      (by rw [Fits]; trivial) low

/-- The sequence criterion, with the first two tests as the empty
candidate. Only the zero-length case needs separate feasibility of P. -/
theorem Normal.test_iff (norm : Normal q s E L) (graph : Graph q H (block q i) E)
    (allowed : ∃ d, P ⊆ H d (q.owner i)) (near : ∀ v ∈ P, E v (q.owner i)) :
    Test q s H E seen L i P ↔ LocalTest q s H seen i P := by
  constructor
  · rintro ⟨us, cand, check⟩
    obtain ⟨r, ord, fits⟩ := pass_sound graph.seed check
    obtain ⟨d, rep⟩ := graph.extend r ord
    obtain ⟨_, trace, exit | before⟩ := cand.sound norm graph rep ord fits
    · obtain ⟨e, hp⟩ := allowed
      exact ⟨H e, ⟨e, fun _ _ => rfl⟩, hp, .stop exit⟩
    · refine ⟨H d, ⟨d, fun _ _ => rfl⟩, ?_, trace⟩
      rw [lock] at before
      intro v hv
      have edge := near _ hv
      obtain ⟨vb, ib⟩ := graph.internal _ _ edge
      exact (rep _ _ vb ib).mpr ⟨edge, before v hv⟩
  · rintro ⟨K, ⟨d, same⟩, hp, path⟩
    obtain ⟨r, ord, rep⟩ := graph.project d
    have rk : Represents q (block q i) E K r := by
      intro u v hu hv
      rw [same v hv]
      exact rep u v hu hv
    have before : ∀ v ∈ P, r (q.owner i) < r v := by
      intro v hv
      obtain ⟨vb, ib⟩ := graph.internal _ _ (near v hv)
      exact ((rk _ _ vb ib).mp (hp hv)).2
    obtain ⟨us, cand, fits⟩ := norm.complete rk path rfl before
    exact ⟨us, cand, pass_complete graph.noloop ord fits (fun _ _ h => h)⟩

theorem Normal.realizable {rank : B → ℕ} (norm : Normal q s E L)
    (graph : Graph q H (block q i) E) (layout : Layout q H rank)
    (allowed : ∃ d, P ⊆ H d (q.owner i)) (near : ∀ v ∈ P, E v (q.owner i)) :
    Test q s H E (stage q s H (rank (block q i))) L i P ↔
      ∃ d, Live q s (H d) i ∧ P ⊆ H d (q.owner i) :=
  (norm.test_iff graph allowed near).trans (layout.test_iff s i P)

end Mec.CtfMec.CutCompressed
#print axioms Mec.CtfMec.CutCompressed.Normal.follow
#print axioms Mec.CtfMec.CutCompressed.Candidate.sound
#print axioms Mec.CtfMec.CutCompressed.prepend
#print axioms Mec.CtfMec.CutCompressed.after_start
#print axioms Mec.CtfMec.CutCompressed.Suffix.add
#print axioms Mec.CtfMec.CutCompressed.Candidate.first
#print axioms Mec.CtfMec.CutCompressed.Normal.compress
#print axioms Mec.CtfMec.CutCompressed.Normal.complete
#print axioms Mec.CtfMec.CutCompressed.Normal.test_iff
#print axioms Mec.CtfMec.CutCompressed.Normal.realizable
