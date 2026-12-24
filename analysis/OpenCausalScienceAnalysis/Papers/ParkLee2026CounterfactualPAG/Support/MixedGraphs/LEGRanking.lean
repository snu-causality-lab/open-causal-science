import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkSchedule

/-! Enumerated acyclic graphs have a topological rank. Rank is the largest
size of a directed path ending at the vertex. -/

namespace CtfLean.LEGRanking

open BowDownward MaximalProjectionCompletion FiniteExogenous LEGMarkSelection
open LatentProjection MAGMarkExtension LEGMarkSchedule SCMMarkTransfer MSeparation

private inductive EndingPath {V : Type} (edges : Rel V) : V → List V → Prop
  | root (v : V) : EndingPath edges v [v]
  | extend {x y : V} {rest : List V} :
      EndingPath edges x rest → edges x y → EndingPath edges y (y :: rest)

private theorem ancestor_of_member {V : Type} {edges : Rel V} {v z : V} {vertices : List V}
    (path : EndingPath edges v vertices) (member : z ∈ vertices) : Ancestor edges z v := by
  induction path with
  | root x =>
    have same := List.mem_singleton.mp member
    subst z
    exact .refl x
  | extend before edge ih =>
    rcases List.mem_cons.mp member with rfl | prior
    · exact .refl _
    · exact .tail (ih prior) edge

private theorem path_nodup {V : Type} {g : Diagram V} (acyclic : Acyclic g)
    {v : V} {vertices : List V} (path : EndingPath g.directed v vertices) : vertices.Nodup := by
  induction path with
  | root => simp
  | extend before edge ih =>
    exact List.nodup_cons.mpr ⟨fun has => acyclic edge (ancestor_of_member before has), ih⟩

private theorem maximum_of_bounded_predicate (P : Nat → Prop)
    (someValue : ∃ n, P n) (bound : Nat) (bounded : ∀ n, P n → n ≤ bound) :
    ∃ maxlen, P maxlen ∧ ∀ n, P n → n ≤ maxlen := by
  classical
  induction bound with
  | zero =>
    obtain ⟨n, candidate⟩ := someValue
    have eq := Nat.eq_zero_of_le_zero (bounded n candidate)
    subst n
    exact ⟨0, candidate, bounded⟩
  | succ prior ih =>
    by_cases atTop : P (prior + 1)
    · exact ⟨prior + 1, atTop, bounded⟩
    · apply ih
      intro n candidate
      have upper := bounded n candidate
      have ne : n ≠ prior + 1 := fun eq => atTop (eq ▸ candidate)
      omega

theorem finite_acyclic_has_ranking {V : Type} (finite : Enumerated V)
    (g : Diagram V) (acyclic : Acyclic g) :
    ∃ rank, Ranking g rank := by
  obtain ⟨vertices, all⟩ := finite
  let pathLength (v : V) (n : Nat) : Prop := ∃ path, EndingPath g.directed v path ∧ path.length = n
  have possible (v : V) : ∃ n, pathLength v n :=
    ⟨1, [v], .root v, rfl⟩
  have bounded (v : V) (n : Nat) : pathLength v n → n ≤ vertices.length := by
    rintro ⟨path, ends, rfl⟩
    exact (path_nodup acyclic ends).length_le_of_subset (fun {x} _ => all x)
  have maxima (v : V) := maximum_of_bounded_predicate (pathLength v) (possible v) vertices.length (bounded v)
  let rank (v : V) := Classical.choose (maxima v)
  have specs (v : V) := Classical.choose_spec (maxima v)
  refine ⟨rank, ?_⟩
  intro x y edge
  obtain ⟨path, ends, size⟩ := (specs x).1
  have available : pathLength y (rank x + 1) :=
    ⟨y :: path, .extend ends edge, congrArg (· + 1) size⟩
  exact (specs y).2 _ available

theorem finite_sequence_to_subsuming_mag {V : Type} {g h : Diagram V} (finite : Enumerated V)
    (localSufficiency : LocalMarkSufficiency V)
    (gMAG : BaseMAG g) (hMAG : BaseMAG h) (equivalent : MarkovEquivalent g h)
    (loyal : Subrel h.directed g.directed) :
    ∃ h', SameMarkedEdges h' h ∧ MarkSequence h' g := by
  obtain ⟨rank, increases⟩ := finite_acyclic_has_ranking finite g (fun {_ _} => gMAG.acyclic _ _)
  exact sequence_to_subsuming_mag finite localSufficiency gMAG hMAG equivalent loyal rank increases

open WorldTerms HiddenElimination ObservedProjection

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}

/-- For an enumerated observed set, the two literature inputs are local
mark-change sufficiency and existence of the supplied loyal equivalent MAG. -/
theorem finite_response_transfer_to_loyal_mag {graph : Graph Full}
    (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (finite : Enumerated (Observed visible)) (localSufficiency : LocalMarkSufficiency (Observed visible))
    {base leg : Diagram (Observed visible)} (projection : ProjectsTo (ordinaryProjection scm visible) base)
    (baseMAG : BaseMAG base) (witness : LoyalEquivalent base leg) :
    ∃ (finalGraph : Graph Full) (final : RootSCM Value RootValue finalGraph),
      ProjectsTo (ordinaryProjection final visible) leg ∧
        (∀ state hard x, runHard final.toModel state hard x = runHard scm.toModel state hard x) := by
  obtain ⟨rank, increases⟩ :=
    finite_acyclic_has_ranking finite leg (fun {_ _} => witness.mag.acyclic _ _)
  exact response_transfer_to_loyal_mag scm visible finite localSufficiency projection baseMAG witness
    rank increases

#print axioms finite_acyclic_has_ranking
#print axioms finite_sequence_to_subsuming_mag
#print axioms finite_response_transfer_to_loyal_mag

end CtfLean.LEGRanking
