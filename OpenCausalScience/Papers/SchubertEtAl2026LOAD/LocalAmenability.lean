module
public import OpenCausalScience.Papers.Chickering2002.ExactActiveWalk
public import OpenCausalScience.Papers.HenckelEtAl2022.DAGOSet
public import OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence

/-! # The local amenability query in a DAG representative

Schubert, Claassen and Magliacane (AISTATS 2026), Algorithm 2 and Lemma
4.3. A directed sibling–outcome path avoiding the treatment stays
active when conditioning on the treatment and any subset of parents
of the sibling. The resulting obstruction transfers across a DAG
equivalence class. Lifting partially directed CPDAG paths to such
representatives is a separate statement.

Source: https://proceedings.mlr.press/v300/schubert26a.html
-/

namespace OpenCausalScience.Papers.SchubertEtAl2026LOAD.LocalAmenability

open Chickering2002 (ExactWalk ExactTurn)
open HenckelEtAl2022.DAGOSet (DirectedPath)
open KimEtAl2026.BayesBall (Direction)
open KimEtAl2026.BayesBallCorrectness (Conditioning DConnected)
open VermaPearl1990.DAGEquivalence (Adjacent SameDConnections adjacent_dConnected)

@[expose] public section

variable {n : Nat}

def localCondition (parents : Fin n → Bool) (treatment v : Fin n) : Bool :=
  parents v || v == treatment

private theorem opens_after_source {G : DAG n} {parents : Fin n → Bool}
    {treatment source v : Fin n}
    (parentArrows : ∀ u, parents u = true → G.edge u source = true)
    (ranked : G.rank source < G.rank v) (avoids : v ≠ treatment) :
    localCondition parents treatment v = false := by
  have outside : parents v = false := Bool.eq_false_iff.mpr fun parent =>
    Nat.lt_asymm ranked (G.edge_increases _ _ (parentArrows v parent))
  simp [localCondition, outside, avoids]

private theorem exact_forward {G : DAG n} {parents : Fin n → Bool}
    {treatment source start target : Fin n}
    (parentArrows : ∀ u, parents u = true → G.edge u source = true)
    (path : DirectedPath G (· ≠ treatment) start target)
    (outside : localCondition parents treatment start = false)
    (ranked : G.rank source ≤ G.rank start) (arrival : Direction) :
    ExactWalk G (localCondition parents treatment) (start, arrival) (target, .down) := by
  induction path generalizing arrival with
  | @single _ finish edge =>
    exact .cons (v := (finish, .down)) edge (by simp [ExactTurn, outside]) (.nil _)
  | @prepend start mid _ edge avoids _ ih =>
    have later : G.rank source < G.rank mid :=
      Nat.lt_of_le_of_lt ranked (G.edge_increases _ _ edge)
    have midOutside := opens_after_source parentArrows later avoids
    exact .cons (v := (mid, .down)) edge (by simp [ExactTurn, outside])
      (ih midOutside (Nat.le_of_lt later) .down)

/-- A directed witness path rooted at the sibling disproves the local CI
exactly under the conditioning used by Algorithm 2. -/
theorem directed_path_connects_after_local_conditioning {G : DAG n}
    {parents : Fin n → Bool} {treatment sibling outcome : Fin n}
    (parentArrows : ∀ u, parents u = true → G.edge u sibling = true)
    (siblingOutside : sibling ≠ treatment) (outcomeOutside : outcome ≠ treatment)
    (path : DirectedPath G (· ≠ treatment) sibling outcome) :
    DConnected (Conditioning.ofPredicate G (localCondition parents treatment)) sibling outcome := by
  have notParent : parents sibling = false := Bool.eq_false_iff.mpr fun member =>
    G.no_directed_cycle sibling (.single (parentArrows sibling member))
  have siblingOpen : localCondition parents treatment sibling = false := by
    simp [localCondition, notParent, siblingOutside]
  have outcomeOpen :=
    opens_after_source parentArrows (G.rank_lt_of_directedWalk path.to_walk) outcomeOutside
  exact (exact_forward parentArrows path siblingOpen (Nat.le_refl _) .up).dConnected siblingOpen outcomeOpen

/-- A single adjacency also rejects the CI test, without needing a direction,
provided its endpoints are outside the conditioning set. -/
theorem adjacent_fails_local_separation {G : DAG n} {parents : Fin n → Bool}
    {treatment sibling outcome : Fin n} (edge : Adjacent G sibling outcome)
    (siblingOutside : localCondition parents treatment sibling = false)
    (outcomeOutside : localCondition parents treatment outcome = false) :
    DConnected (Conditioning.ofPredicate G (localCondition parents treatment)) sibling outcome :=
  adjacent_dConnected (Conditioning.ofPredicate G (localCondition parents treatment))
    edge siblingOutside outcomeOutside

/-- A passing CI query excludes every directed witness of this form in
every Markov-equivalent representative for which the conditioning parents
remain parents of the sibling. -/
theorem local_separation_excludes_witness_in_class {G H : DAG n}
    {parents : Fin n → Bool} {treatment sibling outcome : Fin n}
    (same : SameDConnections G H)
    (parentArrows : ∀ u, parents u = true → H.edge u sibling = true)
    (siblingOutside : sibling ≠ treatment) (outcomeOutside : outcome ≠ treatment)
    (separated : ¬ DConnected
      (Conditioning.ofPredicate G (localCondition parents treatment)) sibling outcome) :
    ¬ DirectedPath H (· ≠ treatment) sibling outcome := by
  intro path
  exact separated ((same _ _ _).mpr
    (directed_path_connects_after_local_conditioning parentArrows siblingOutside outcomeOutside path))

end
end OpenCausalScience.Papers.SchubertEtAl2026LOAD.LocalAmenability
