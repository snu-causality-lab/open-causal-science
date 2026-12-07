module
public import OpenCausalScience.Papers.SaadatiTian2019.ListMAdj

/-! # Two m-graphs on which ListMAdj outputs nothing

Saadati and Tian (ECML PKDD 2019, camera-ready), Theorem 2 claims that
ListMAdj returns every set satisfying the m-adjustment criterion,
[page 12](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=12).
In both graphs below the treatment `X` and the outcome `Y` are always
observed, and the empty set satisfies Definition 8.

In the first graph `X → M → Y` with `M` partially observed and its
indicator `R_M` isolated. Then `D_pcp(X, Y)` contains `M` but not `R_M`, so
the candidate set of line 3 is `{R_M}` while `I = ∅`. Line 10 has no
variable to choose and line 7 never sees `I = E`.

In the second graph `X → Y → R_V` and the partially observed `V` is
isolated. Now `R_V ∈ D_pcp(X, Y)` but `V` is a candidate. Line 10 must pick
`V`, and line 14 skips it because `R_V ∉ E`.

Both statements hold for every test at line 6 and every choice at line 10.
-/

namespace OpenCausalScience.Papers.SaadatiTian2019.OrphanIndicator

open OpenCausalScience Criterion ListMAdj

@[expose] public section

/-! ## The orphan indicator -/

abbrev x : Fin 4 := 0
abbrev mid : Fin 4 := 1
abbrev y : Fin 4 := 2
abbrev r : Fin 4 := 3

def orphanRole (v : Fin 4) : Role :=
  if v = mid then .partiallyObserved else if v = r then .indicator else .observed

def orphan : MGraph 4 where
  graph := directedGraph [(x, mid), (mid, y)] (by decide)
  role := orphanRole
  response _ := r
  response_indicator := by decide
  response_injective := by decide
  indicator_not_parent := by decide

theorem orphan_empty_satisfies : Criterion orphan (· == x) (· == y) noVertex :=
  (criterion_iff _ _ _ _).mp (by cbv)

theorem orphan_split : dpcp orphan.graph (· == x) (· == y) mid = true ∧
    dpcp orphan.graph (· == x) (· == y) r = false :=
  ⟨by cbv, by cbv⟩

/-- Theorem 2 fails on this m-graph: no run outputs the empty set or any
other set. -/
theorem orphan_no_output (test : (Fin 4 → Bool) → (Fin 4 → Bool) → Bool) (Z : Fin 4 → Bool) :
    ¬ ListMAdjOutputs orphan test (· == x) (· == y) Z := by
  refine no_output_of_split_pair orphan test _ _ (by decide) mid rfl rfl rfl ?_ Z
  rw [orphan_split.1]
  exact fun h => Bool.noConfusion (h.trans orphan_split.2)

/-! ## The excluded indicator -/

abbrev x' : Fin 4 := 0
abbrev y' : Fin 4 := 1
abbrev isolated : Fin 4 := 2
abbrev r' : Fin 4 := 3

def excludedRole (v : Fin 4) : Role :=
  if v = isolated then .partiallyObserved else if v = r' then .indicator else .observed

def excluded : MGraph 4 where
  graph := directedGraph [(x', y'), (y', r')] (by decide)
  role := excludedRole
  response _ := r'
  response_indicator := by decide
  response_injective := by decide
  indicator_not_parent := by decide

theorem excluded_empty_satisfies : Criterion excluded (· == x') (· == y') noVertex :=
  (criterion_iff _ _ _ _).mp (by cbv)

theorem excluded_split : dpcp excluded.graph (· == x') (· == y') isolated = false ∧
    dpcp excluded.graph (· == x') (· == y') r' = true :=
  ⟨by cbv, by cbv⟩

theorem excluded_no_output (test : (Fin 4 → Bool) → (Fin 4 → Bool) → Bool) (Z : Fin 4 → Bool) :
    ¬ ListMAdjOutputs excluded test (· == x') (· == y') Z := by
  refine no_output_of_split_pair excluded test _ _ (by decide) isolated rfl rfl rfl ?_ Z
  rw [excluded_split.1]
  exact fun h => Bool.noConfusion (h.trans excluded_split.2)

/-- The completeness claim of Theorem 2 fails for every line-6 test. -/
theorem list_m_adj_incomplete (test : (Fin 4 → Bool) → (Fin 4 → Bool) → Bool) :
    ¬ ∀ Z, Criterion orphan (· == x) (· == y) Z → ListMAdjOutputs orphan test (· == x) (· == y) Z :=
  fun complete => orphan_no_output test noVertex (complete noVertex orphan_empty_satisfies)

end

end OpenCausalScience.Papers.SaadatiTian2019.OrphanIndicator
