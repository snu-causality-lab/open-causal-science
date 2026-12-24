import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelAncestry
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedComponentAtoms

/-! The fixed-diagram normalized term of a single unassigned outcome keeps
its actual mechanism occurrences, including literal-distinct parallel inputs. -/

namespace CtfLean.PAGParallelNormalization

open WorldTerms Congruence NormalizedComponentAtoms TaggedNormalizedSupport PAGParallelAncestry

universe v
variable {V : Type} {Value : V → Type v} {graph : Graph V} {Y : V}

private theorem rank_of_subterm_le
    {root : Term Value graph Y} {x : V} {term : Term Value graph x}
    (below : Subterm root term) : graph.rank x ≤ graph.rank Y := by
  induction below with
  | root => exact Nat.le_refl _
  | argument _ edge _ ih => exact Nat.le_trans ih (Nat.le_of_lt (graph.parentBefore edge))

private theorem same_or_lower_subterm {root : Term Value graph Y} {x : V} {term : Term Value graph x}
    (below : Subterm root term) :
    graph.rank x < graph.rank Y ∨ ∃ same : Y = x, (same ▸ root) = term := by
  cases below with
  | root => exact .inr ⟨rfl, rfl⟩
  | argument _ edge child => exact .inl (Nat.lt_of_le_of_lt (rank_of_subterm_le child) (graph.parentBefore edge))

abbrev targetAtom (term : Term Value graph Y) (label : Value Y) : TermAtom Value graph :=
  ⟨Y, term, label⟩

private theorem equals_below_outcome {root : Term Value graph Y} {label : Value Y}
    {x : V} {first second : Term Value graph x} (derived : Derives [targetAtom root label] first second)
    (lower : graph.rank x < graph.rank Y) : first = second := by
  let Unchanged {v : V} (a b : Term Value graph v) := graph.rank v < graph.rank Y → a = b
  refine derives_least @Unchanged ?_ ?_ ?_ ?_ ?_ derived lower
  · intro atom present less
    rw [List.mem_singleton] at present
    subst atom
    exact (Nat.lt_irrefl _ less).elim
  · intro _ _ _ _
    rfl
  · intro _ _ _ equal less
    exact (equal less).symm
  · intro _ _ _ _ left right less
    exact (left less).trans (right less)
  · intro head left right _ _ args less
    apply congrArg (Term.mechanism head)
    funext p edge
    exact args p edge (Nat.lt_trans (graph.parentBefore edge) less)

private theorem carrier_at_outcome_rank {root : Term Value graph Y} {label : Value Y}
    {x : V} {term : Term Value graph x}
    (appears : Appears [targetAtom root label] term) (atLeast : graph.rank Y ≤ graph.rank x) :
    ∃ same : Y = x, ((same ▸ root) = term) ∨ ((same ▸ (Term.constant Y label : Term Value graph Y)) = term) := by
  obtain ⟨atom, occurs, below⟩ := appears
  rw [List.mem_singleton] at occurs
  subst atom
  rcases below with fromTerm | fromLabel
  · rcases same_or_lower_subterm fromTerm with early | ⟨same, result⟩
    · exact (Nat.not_lt_of_ge atLeast early).elim
    · exact ⟨same, .inl result⟩
  · rcases same_or_lower_subterm fromLabel with early | ⟨same, result⟩
    · exact (Nat.not_lt_of_ge atLeast early).elim
    · exact ⟨same, .inr result⟩

private theorem constant_at_outcome_rank
    {args : (p : V) → graph.parent p Y → Term Value graph p} {label : Value Y}
    {x : V} {value : Value x}
    (appears : Appears [targetAtom (.mechanism Y args) label] (.constant x value))
    (atLeast : graph.rank Y ≤ graph.rank x) :
    ∃ same : Y = x, (same ▸ label) = value := by
  obtain ⟨same, result⟩ := carrier_at_outcome_rank appears atLeast
  subst x
  rcases result with isMechanism | isConstant
  · cases isMechanism
  · have equality : label = value := by injection isConstant
    exact ⟨rfl, equality⟩

/-- A single equality with a structural equation at its root has consistent
ground congruence at every alphabet containing the query labels. -/
theorem singleton_mechanism_consistent
    (args : (p : V) → graph.parent p Y → Term Value graph p) (label : Value Y) :
    ¬ Inconsistent [targetAtom (.mechanism Y args) label] := by
  rintro ⟨x, first, second, different, derived⟩
  by_cases lower : graph.rank x < graph.rank Y
  · have same := equals_below_outcome derived lower
    exact different (by injection same)
  · have noLower := Nat.le_of_not_lt lower
    have occurs := derives_appears derived
    obtain ⟨same, left⟩ := constant_at_outcome_rank occurs.1 noLower
    obtain ⟨_, right⟩ := constant_at_outcome_rank occurs.2 noLower
    exact different (left.symm.trans right)

private theorem unchanged_below {root : Term Value graph Y} {label : Value Y}
    (consistent : ¬ Inconsistent [targetAtom root label]) {x : V} (term : Term Value graph x)
    (lower : graph.rank x < graph.rank Y) :
    replaceForced (chooseForcedValue [targetAtom root label]) term = term := by
  induction term with
  | constant => rfl
  | mechanism head args ih =>
    simp only [replaceForced]
    split
    · rename_i value effective
      have forced := (chooseForcedValue_correct consistent (.mechanism head args) value).mp effective
      have impossible := equals_below_outcome forced lower
      cases impossible
    · apply congrArg (Term.mechanism head)
      funext p edge
      exact ih p edge (Nat.lt_trans (graph.parentBefore edge) lower)

private theorem normalize_root_unchanged
    (args : (p : V) → graph.parent p Y → Term Value graph p) (label : Value Y) :
    normalizeProper (chooseForcedValue [targetAtom (.mechanism Y args) label]) (.mechanism Y args) =
      .mechanism Y args := by
  simp only [normalizeProper]
  apply congrArg (Term.mechanism Y)
  funext p edge
  exact unchanged_below (singleton_mechanism_consistent args label) _ (graph.parentBefore edge)

/-- The normalization actually employed by the fixed-diagram theorem
retains exactly the original rooted equation for a single queried outcome. -/
theorem normalized_atom_iff [Fintype V]
    (args : (p : V) → graph.parent p Y → Term Value graph p) (label : Value Y)
    (atom : TermAtom Value graph) :
    atom ∈ blockAtoms [targetAtom (.mechanism Y args) label] (fun _ => True) ↔
      atom = targetAtom (.mechanism Y args) label := by
  let single := targetAtom (.mechanism Y args) label
  have consistent := singleton_mechanism_consistent args label
  rw [mem_blockAtoms [single] consistent]
  constructor
  · rintro ⟨head, child, out, _, selected, rfl⟩
    have forced := (chooseForcedValue_correct consistent (.mechanism head child) out).mp selected
    have occurs := derives_appears forced
    have atLeast : graph.rank Y ≤ graph.rank head := by
      by_contra! lower
      have impossible := equals_below_outcome forced lower
      cases impossible
    obtain ⟨same, result⟩ := carrier_at_outcome_rank occurs.1 atLeast
    subst head
    have rootEq : args = child := by
      rcases result with isMechanism | isConstant
      · injection isMechanism
      · cases isConstant
    subst child
    obtain ⟨_, sameLabel⟩ := constant_at_outcome_rank occurs.2 atLeast
    subst out
    rw [normalize_root_unchanged]
  · intro equality
    subst atom
    refine ⟨Y, args, label, trivial, ?_, ?_⟩
    · exact (chooseForcedValue_correct consistent (.mechanism Y args) label).mpr
        (Derives.hypothesis single (List.mem_singleton.mpr rfl))
    · rw [normalize_root_unchanged]

variable {k : Nat} [DecidableEq V] [Fintype V]

/-- In the selected compatible orientation, every directed ancestor in
the treatment-deleted graph has a representative in the exact normalized
query, with the original target and natural references unchanged. -/
theorem exact_parallel_normalized_support_iff (query : ParallelQuery Value k) (source : V) :
    (∃ atom ∈ blockAtoms [compileAtom graph query.plan query.atom] (fun _ => True),
      UsesMechanism source atom.term) ↔
      ReachWithin graph.parent (· ≠ query.treatment) source query.outcome := by
  let args (p : V) (_ : graph.parent p query.outcome) :=
    compile graph query.plan (Fin.last k) p
  have root : compileAtom graph query.plan query.atom = targetAtom (.mechanism query.outcome args) query.outcomeValue := by
    unfold compileAtom ParallelQuery.atom
    simp only
    rw [compile, query.receiver_outcome_unassigned]
  have support := query.receiver_support_iff graph source
  have folded : UsesMechanism source (compileAtom graph query.plan query.atom).term ↔ _ :=
    support
  rw [root] at folded ⊢
  constructor
  · rintro ⟨atom, present, used⟩
    have same := (normalized_atom_iff args query.outcomeValue atom).mp present
    exact folded.mp (same ▸ used)
  · intro path
    exact ⟨_, (normalized_atom_iff args query.outcomeValue _).mpr rfl, folded.mpr path⟩

#print axioms singleton_mechanism_consistent
#print axioms normalized_atom_iff
#print axioms exact_parallel_normalized_support_iff

end CtfLean.PAGParallelNormalization
