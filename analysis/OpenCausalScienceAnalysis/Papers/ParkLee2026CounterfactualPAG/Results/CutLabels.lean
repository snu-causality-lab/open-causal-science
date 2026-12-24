import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutCompressed

/-!
# Reading the line-5 labels from PAST rows before consistency rewiring

A row is indexed by the response that specifies an intervention. A
vertex in the row is either missing, fixed, or represented by a typed
response reference. A reference can be an intervention value or a
normalized free response. The intervention set distinguishes those cases.
-/

namespace Mec.CtfMec.CutLabels

open Mec.CtfMec.CutSuccess Mec.CtfMec.CutSequence Mec.CtfMec.CutCompressed

variable {n : ℕ} {I B : Type} {X : Fin n → Type} {q : Query I B X}
  {s raw : Plan q} {E : Fin n → Fin n → Prop}

structure Rows (q : Query I B X) where
  intervened : I → Set (Fin n)
  read : I → ∀ v, Option (Slot q v)

def refAt (q : Query I B X) (i : I) : Ref q (q.owner i) := ⟨i, rfl⟩

def Rows.labels (rows : Rows q) : Labels I n where
  same j i := q.owner i ∉ rows.intervened j ∧
    rows.read j (q.owner i) = some (.inr (refAt q i))
  nested j i := q.owner i ∈ rows.intervened j ∧
    rows.read j (q.owner i) = some (.inr (refAt q i))
  omitSet := rows.intervened

/-- The destination is a normalized free response in its own row.
Literals occur only at interventions. Every free response reads exactly
the row entries at its neighbors, so all those entries are present. -/
structure Prepared (rows : Rows q) (raw : Plan q) (E : Fin n → Fin n → Prop) : Prop where
  self : ∀ j, rows.labels.same j j
  literal : ∀ j v a, rows.read j v = some (.inl a) → v ∈ rows.intervened j
  neighbor : ∀ j k v, rows.labels.same j k → E v (q.owner k) →
    rows.read j v = some (raw k v)

theorem preserved (swap : Rewire q raw s) {k : I} {v : Fin n} {a : Ref q v}
    (h : raw k v = .inr a) : s k v = .inr a := by
  rcases swap k v with same | ⟨_, _, lit, _⟩
  · exact same.symm.trans h
  · rw [h] at lit
    contradiction

theorem original (swap : Rewire q raw s) {i k : I}
    (sup : Supplies q s i k) (free : ¬ q.queried i) :
    raw k (q.owner i) = .inr (refAt q i) := by
  obtain ⟨a, hi, input⟩ := sup
  have same : a = refAt q i := Subtype.ext hi
  rw [same] at input
  rcases swap k (q.owner i) with eq | ⟨b, queried, _, slot⟩
  · exact eq.trans input
  · have eq : b = refAt q i := Sum.inr.inj (slot.symm.trans input)
    rw [eq] at queried
    exact (free queried).elim

theorem Prepared.normal {rows : Rows q} (prep : Prepared rows raw E) (swap : Rewire q raw s) :
    Normal q s E rows.labels := by
  refine ⟨prep.self, fun _ _ h => h.1, ?_, ?_, ?_⟩
  · intro j k u same edge free
    have read := prep.neighbor j k u same edge
    cases h : raw k u with
    | inl a =>
      rw [h] at read
      exact (free (prep.literal _ _ _ read)).elim
    | inr a =>
      rw [h] at read
      rcases a with ⟨i, hi⟩
      change q.owner i = u at hi
      subst u
      exact ⟨i, rfl, ⟨free, read⟩, refAt q i, rfl, preserved swap h⟩
  · intro j k i same edge source
    have read := prep.neighbor j k (q.owner i) same edge
    have hit : rows.read j (q.owner i) = some (.inr (refAt q i)) :=
      source.elim (fun h => h.2) (fun h => h.2)
    exact ⟨refAt q i, rfl, preserved swap (Option.some.inj (read.symm.trans hit))⟩
  · intro j k i same edge sup free
    have read := prep.neighbor j k (q.owner i) same edge
    rw [original swap sup free] at read
    by_cases mem : q.owner i ∈ rows.intervened j
    · exact .inr ⟨mem, read⟩
    · exact .inl ⟨mem, read⟩

#print axioms preserved
#print axioms original
#print axioms Prepared.normal

end Mec.CtfMec.CutLabels
