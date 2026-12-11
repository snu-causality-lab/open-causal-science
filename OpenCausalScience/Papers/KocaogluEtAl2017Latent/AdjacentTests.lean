module
public import OpenCausalScience.Papers.KocaogluEtAl2017Latent.AncestralRelations

/-! # Target incidence for adjacent latent tests

The graph construction for a supplied matching in Kocaoglu, Shanmugam
and Bareinboim (NeurIPS 2017), Algorithm 5.
https://proceedings.neurips.cc/paper/2017/file/291d43c696d8c3704cdbe0a72ade5f6c-Paper.pdf#page=9
-/

namespace OpenCausalScience.Papers.KocaogluEtAl2017Latent.AdjacentTests

open AncestralRelations (cut)

@[expose] public section

variable {n : Nat}

def endpoints (edges : List (Fin n × Fin n)) : List (Fin n) :=
  edges.flatMap fun (tail, head) => [tail, head]

/-- The batch arrows form the graph induced by their pairwise-disjoint endpoints. -/
def IsInducedMatching (G : DAG n) (edges : List (Fin n × Fin n)) : Prop :=
  (∀ u v, (u, v) ∈ edges → G.edge u v = true) ∧
  (endpoints edges).Nodup ∧
  ∀ u v, u ∈ endpoints edges → v ∈ endpoints edges → G.edge u v = true → (u, v) ∈ edges

def seeTargets (G : DAG n) (edges : List (Fin n × Fin n)) (u : Fin n) : Bool :=
  !(endpoints edges).contains u &&
    (endpoints edges).any (G.edge u)

def doTargets (G : DAG n) (edges : List (Fin n × Fin n)) (u : Fin n) : Bool :=
  seeTargets G edges u || (edges.map Prod.fst).contains u

theorem see_targets_iff (G : DAG n) (edges : List (Fin n × Fin n)) (u : Fin n) :
    seeTargets G edges u = true ↔ u ∉ endpoints edges ∧
      ∃ v ∈ endpoints edges, G.edge u v = true := by
  simp [seeTargets, Bool.eq_false_iff, List.any_eq_true]

theorem do_targets_iff (G : DAG n) (edges : List (Fin n × Fin n)) (u : Fin n) :
    doTargets G edges u = true ↔ seeTargets G edges u = true ∨ ∃ v, (u, v) ∈ edges := by
  simp only [doTargets, Bool.or_eq_true, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro (see | ⟨⟨x, v⟩, belongs, rfl⟩)
    · exact .inl see
    · exact .inr ⟨v, belongs⟩
  · rintro (see | ⟨v, belongs⟩)
    · exact .inl see
    · exact .inr ⟨(u, v), belongs, rfl⟩

private theorem tail_mem_endpoints {edges : List (Fin n × Fin n)} {u v : Fin n}
    (belongs : (u, v) ∈ edges) : u ∈ endpoints edges :=
  List.mem_flatMap.mpr ⟨(u, v), belongs, by simp⟩

private theorem head_mem_endpoints {edges : List (Fin n × Fin n)} {u v : Fin n}
    (belongs : (u, v) ∈ edges) : v ∈ endpoints edges :=
  List.mem_flatMap.mpr ⟨(u, v), belongs, by simp⟩

private theorem head_not_tail (edges : List (Fin n × Fin n)) (distinct : (endpoints edges).Nodup)
    {u v w : Fin n} (incoming : (u, v) ∈ edges) (outgoing : (v, w) ∈ edges) : False := by
  induction edges with
  | nil => simp at incoming
  | cons first rest ih =>
    obtain ⟨a, b⟩ := first
    change (a :: b :: endpoints rest).Nodup at distinct
    obtain ⟨aFresh, bDistinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨bFresh, restDistinct⟩ := List.nodup_cons.mp bDistinct
    rcases List.mem_cons.mp incoming with equalIn | restIncoming
    · have headEq : v = b := congrArg Prod.snd equalIn
      rcases List.mem_cons.mp outgoing with equalOut | restOutgoing
      · have tailEq : v = a := congrArg Prod.fst equalOut
        exact aFresh (by simp [← tailEq, headEq])
      · exact bFresh (headEq ▸ tail_mem_endpoints restOutgoing)
    · rcases List.mem_cons.mp outgoing with equalOut | restOutgoing
      · have tailEq : v = a := congrArg Prod.fst equalOut
        exact aFresh (List.mem_cons_of_mem _ (tailEq ▸ head_mem_endpoints restIncoming))
      · exact ih restDistinct restIncoming restOutgoing

/-- Each matching tail is added in the do targets. The matching head is
untargeted in both experiments, so the matching arrow survives both cuts. -/
theorem matching_arrow_cut_profile (G : DAG n) (edges : List (Fin n × Fin n))
    (matching : IsInducedMatching G edges) {u v : Fin n} (belongs : (u, v) ∈ edges) :
    seeTargets G edges u = false ∧ seeTargets G edges v = false ∧
      doTargets G edges u = true ∧ doTargets G edges v = false ∧
      (cut G (seeTargets G edges)).edge u v = true ∧
      (cut G (doTargets G edges)).edge u v = true := by
  have seeU : seeTargets G edges u = false := Bool.eq_false_iff.mpr
    (fun h => ((see_targets_iff G edges u).mp h).1 (tail_mem_endpoints belongs))
  have seeV : seeTargets G edges v = false := Bool.eq_false_iff.mpr
    (fun h => ((see_targets_iff G edges v).mp h).1 (head_mem_endpoints belongs))
  have doU : doTargets G edges u = true :=
    (do_targets_iff G edges u).mpr (.inr ⟨v, belongs⟩)
  have doV : doTargets G edges v = false := by
    apply Bool.eq_false_iff.mpr
    rintro h
    rcases (do_targets_iff G edges v).mp h with see | ⟨w, tail⟩
    · simp [seeV] at see
    · exact head_not_tail edges matching.2.1 belongs tail
  simp [seeU, seeV, doU, doV, cut, matching.1 u v belongs]

/-- The induced matching condition accounts for every arrow entering an
endpoint. A parent is either the matched tail or targeted in both experiments. -/
theorem parent_is_matched_or_targeted (G : DAG n) (edges : List (Fin n × Fin n))
    (matching : IsInducedMatching G edges) {u v : Fin n}
    (vEndpoint : v ∈ endpoints edges) (parent : G.edge u v = true) :
    (u, v) ∈ edges ∨ (seeTargets G edges u = true ∧ doTargets G edges u = true) := by
  by_cases uEndpoint : u ∈ endpoints edges
  · exact .inl (matching.2.2 u v uEndpoint vEndpoint parent)
  · have see := (see_targets_iff G edges u).mpr ⟨uEndpoint, v, vEndpoint, parent⟩
    exact .inr ⟨see, (do_targets_iff G edges u).mpr (.inl see)⟩

/-! ## The supplied CGA batch fixture -/

def fixtureArrows : List (Fin 6 × Fin 6) := [(0, 1), (2, 3), (4, 0), (5, 3)]

def fixture : DAG 6 where
  edge u v := fixtureArrows.contains (u, v)
  rank v := ([1, 2, 0, 1, 0, 0] : List Nat)[v.val]?.getD 0
  edge_increases := by decide

def fixtureFirstBatch : List (Fin 6 × Fin 6) := [(0, 1), (2, 3)]

def fixtureSecondBatch : List (Fin 6 × Fin 6) := [(4, 0), (5, 3)]

theorem adjacent_test_fixture :
    IsInducedMatching fixture fixtureFirstBatch ∧
    IsInducedMatching fixture fixtureSecondBatch ∧
    (List.finRange 6).filter (seeTargets fixture fixtureFirstBatch) = [4, 5] ∧
    (List.finRange 6).filter (doTargets fixture fixtureFirstBatch) = [0, 2, 4, 5] ∧
    (List.finRange 6).filter (seeTargets fixture fixtureSecondBatch) = [2] ∧
    (List.finRange 6).filter (doTargets fixture fixtureSecondBatch) = [2, 4, 5] := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

def pathFixture : DAG 4 where
  edge u v := decide (v.val = u.val + 1)
  rank v := v.val
  edge_increases := by decide

/-- The first and third arrows of the four-vertex path are disjoint.
The middle arrow excludes their joint batch. -/
theorem path_end_arrows_are_not_induced :
    ¬IsInducedMatching pathFixture [(0, 1), (2, 3)] := by
  intro matching
  have middle := matching.2.2 1 2 (by decide) (by decide) (by decide)
  exact (by decide : ((1, 2) : Fin 4 × Fin 4) ∉ [(0, 1), (2, 3)]) middle

end
end OpenCausalScience.Papers.KocaogluEtAl2017Latent.AdjacentTests
