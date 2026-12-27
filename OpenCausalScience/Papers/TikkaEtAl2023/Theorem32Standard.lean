module
public import OpenCausalScience.Papers.TikkaEtAl2023.Theorem32Printed

/-! # The congested case of Theorem 32 with standard districts

Extend Figure 4(a) by adding an observed sink `s` and two internal
latent roots with children `(r,s)` and `(e,s)`. The bidirected path
through `s` places `r,e,s` in one district even within the cluster.
- https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf
-/

namespace OpenCausalScience.Papers.TikkaEtAl2023.Theorem32Standard

open TransitClusters
open CComponentDefinition (SharesLatentParent)

@[expose] public section

/-- Vertex order `u₁, u₂, u₃, u₄, r, e, b, a, s`. -/
def originalArrow (u v : Fin 9) : Bool :=
  (u == 0 && (v == 4 || v == 6)) || (u == 1 && (v == 4 || v == 7)) ||
  (u == 2 && (v == 4 || v == 8)) || (u == 3 && (v == 5 || v == 8)) ||
  (u == 4 && v == 5) || (u == 5 && v == 6) || (u == 6 && v == 7)

def originalGraph : DAG 9 where
  edge := originalArrow
  rank := Fin.val
  edge_increases := by
    have ordered : ∀ u v, originalArrow u v = true → u.val < v.val := by decide
    exact ordered

def originalObserved (v : Fin 9) : Bool := decide (v.val ≥ 4)

def cluster (v : Fin 9) : Bool := v == 2 || v == 3 || v == 4 || v == 5 || v == 8

private theorem receiver_iff : ∀ v : Fin 9, Receiver originalGraph cluster v ↔ v = 4 := by
  unfold Receiver
  decide

private theorem emitter_iff : ∀ v : Fin 9, Emitter originalGraph cluster v ↔ v = 5 := by
  unfold Emitter
  decide

private theorem connected_from_receiver (v : Fin 9) :
    ConnectedBy (fun a b => originalGraph.edge a b = true) 4 v := by
  have allVertices : ∀ u : Fin 9,
      u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by decide
  have toEmitter : ConnectedBy (fun a b => originalGraph.edge a b = true) 4 5 :=
    .extend (.refl _) (.inl rfl)
  have toTreatment : ConnectedBy (fun a b => originalGraph.edge a b = true) 4 6 :=
    .extend toEmitter (.inl rfl)
  have toInternalRoot : ConnectedBy (fun a b => originalGraph.edge a b = true) 4 2 :=
    .extend (.refl _) (.inr rfl)
  rcases allVertices v with h | h | h | h | h | h | h | h | h <;> subst v
  · exact .extend (.refl _) (.inr rfl)
  · exact .extend (.refl _) (.inr rfl)
  · exact toInternalRoot
  · exact .extend toEmitter (.inr rfl)
  · exact .refl _
  · exact toEmitter
  · exact toTreatment
  · exact .extend toTreatment (.inl rfl)
  · exact .extend toInternalRoot (.inl rfl)

private theorem trimmed_boundary (u : Fin 9) (member : cluster u = true) :
    ∃ v, (Receiver originalGraph cluster v ∨ Emitter originalGraph cluster v) ∧
      ConnectedBy (trimmedEdge originalGraph cluster) u v := by
  have clusterVertices : ∀ w : Fin 9,
      cluster w = true → w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 8 := by decide
  have rootToSink : trimmedEdge originalGraph cluster 2 8 := by
    simp [trimmedEdge, receiver_iff, emitter_iff]
    decide
  have emitterRootToSink : trimmedEdge originalGraph cluster 3 8 := by
    simp [trimmedEdge, receiver_iff, emitter_iff]
    decide
  have emitterRootToEmitter : trimmedEdge originalGraph cluster 3 5 := by
    simp [trimmedEdge, receiver_iff, emitter_iff]
    decide
  have rootToEmitter : ConnectedBy (trimmedEdge originalGraph cluster) 3 5 :=
    .extend (.refl _) (.inl emitterRootToEmitter)
  have sinkToEmitter : ConnectedBy (trimmedEdge originalGraph cluster) 8 5 :=
    (ConnectedBy.extend (.refl 8) (.inr emitterRootToSink)).append rootToEmitter
  have emitter : Receiver originalGraph cluster 5 ∨ Emitter originalGraph cluster 5 :=
    .inr ((emitter_iff 5).mpr rfl)
  rcases clusterVertices u member with h | h | h | h | h <;> subst u
  · exact ⟨5, emitter, (ConnectedBy.extend (.refl 2) (.inl rootToSink)).append sinkToEmitter⟩
  · exact ⟨5, emitter, rootToEmitter⟩
  · exact ⟨4, .inl ((receiver_iff 4).mpr rfl), .refl _⟩
  · exact ⟨5, emitter, .refl _⟩
  · exact ⟨5, emitter, sinkToEmitter⟩

theorem is_transit_cluster : TransitCluster originalGraph cluster where
  connected u v := (connected_from_receiver u).reverse.append (connected_from_receiver v)
  nonempty := ⟨4, rfl⟩
  sameParents r s hr hs _ _ := by rw [(receiver_iff r).mp hr, (receiver_iff s).mp hs]
  sameChildren e f he hf _ _ := by rw [(emitter_iff e).mp he, (emitter_iff f).mp hf]
  reachesBoundary := trimmed_boundary
  receiverReachesEmitter _ r hr := by
    have same := (receiver_iff r).mp hr
    subst r
    exact ⟨5, (emitter_iff 5).mpr rfl, .inr (.single rfl)⟩
  emitterReachedFromReceiver _ e he := by
    have same := (emitter_iff e).mp he
    subst e
    exact ⟨4, (receiver_iff 4).mpr rfl, .inr (.single rfl)⟩

theorem query_and_emitter_conditions :
    cluster 6 = false ∧ cluster 7 = false ∧ originalObserved 6 = true ∧ originalObserved 7 = true ∧
    (∀ e, Emitter originalGraph cluster e → originalObserved e = true) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro e he
  rw [(emitter_iff e).mp he]
  rfl

theorem latents_are_two_child_roots : ∀ u, originalObserved u = false →
    (∀ v, originalGraph.edge v u = false) ∧
    (List.finRange 9 |>.filter (originalGraph.edge u)).length = 2 := by decide

/-- Internal latent roots have both observed children in the cluster. -/
theorem clustered_latent_children : ∀ u, cluster u = true → originalObserved u = false →
    ∀ v, originalGraph.edge u v = true → cluster v = true ∧ originalObserved v = true := by decide

def internalBidirected (u v : Fin 9) : Prop :=
  cluster u = true ∧ cluster v = true ∧ originalObserved u = true ∧ originalObserved v = true ∧
    u ≠ v ∧ ∃ l, cluster l = true ∧ originalObserved l = false ∧
      originalGraph.edge l u = true ∧ originalGraph.edge l v = true

/-- The standard bidirected district condition holds even in the graph
induced by the cluster, via `r ↔ s ↔ e`. -/
theorem internal_district : ∀ u v, cluster u = true → cluster v = true →
    originalObserved u = true → originalObserved v = true → ConnectedBy internalBidirected u v := by
  have connectedToReceiver (w : Fin 9) (member : cluster w = true)
      (observed : originalObserved w = true) : ConnectedBy internalBidirected 4 w := by
    have observedCluster : ∀ x : Fin 9, cluster x = true →
        originalObserved x = true → x = 4 ∨ x = 5 ∨ x = 8 := by decide
    have toSink : ConnectedBy internalBidirected 4 8 :=
      .extend (.refl _) (.inl ⟨rfl, rfl, rfl, rfl, by decide, 2, rfl, rfl, rfl, rfl⟩)
    rcases observedCluster w member observed with h | h | h <;> subst w
    · exact .refl _
    · exact .extend toSink (.inl ⟨rfl, rfl, rfl, rfl, by decide, 3, rfl, rfl, rfl, rfl⟩)
    · exact toSink
  intro u v cu cv ou ov
  exact (connectedToReceiver u cu ou).reverse.append (connectedToReceiver v cv ov)

theorem sink_has_no_children : ∀ v : Fin 9, originalGraph.edge 8 v = false := by decide

/-- Omitting the sink from the district breaks the internal bidirected
connection through the emitter. -/
theorem emitter_only_shares_latent_with_sink : ∀ v : Fin 9,
    SharesLatentParent originalGraph originalObserved 5 v ↔ v = 8 := by
  unfold SharesLatentParent
  decide

def cutArrows (incoming outgoing : List (Fin 9)) : DAG 9 where
  edge u v := originalGraph.edge u v && !(incoming.contains v || outgoing.contains u)
  rank := originalGraph.rank
  edge_increases u v edge := originalGraph.edge_increases u v (Bool.and_eq_true_iff.mp edge).1

/-- Rule 3 adds `do(e)` in the regime `do(b)`, then Rule 2 exchanges
`do(b)` for observing `b`. The joint law of `(a,b)` is adjusted by `r`. -/
theorem original_identification_separations :
    (∀ u : Fin 9, (cutArrows [6] []).edge u 6 = false) ∧
    (cutArrows [6, 5] []).dSeparated 7 5 [6] = some true ∧
    (cutArrows [5] [6]).dSeparated 7 6 [5] = some true ∧
    (cutArrows [] [5]).dSeparated 5 6 [4] = some true ∧
    (cutArrows [] [5]).dSeparated 5 7 [4] = some true := by decide +kernel

/-- Vertex order `u₁, u₂, t, b, a` after contraction. -/
def quotientArrow (u v : Fin 5) : Bool :=
  (u == 0 && (v == 2 || v == 3)) || (u == 1 && (v == 2 || v == 4)) ||
  (u == 2 && v == 3) || (u == 3 && v == 4)

def quotientGraph : DAG 5 where
  edge := quotientArrow
  rank := Fin.val
  edge_increases := by
    have ordered : ∀ u v, quotientArrow u v = true → u.val < v.val := by decide
    exact ordered

def representative (v : Fin 5) : ContractedVertex cluster :=
  if v == 0 then some ⟨0, rfl⟩
  else if v == 1 then some ⟨1, rfl⟩
  else if v == 2 then none
  else if v == 3 then some ⟨6, rfl⟩
  else some ⟨7, rfl⟩

local instance (u v : ContractedVertex cluster) : Decidable (contractedEdge originalGraph cluster u v) := by
  cases u <;> cases v <;> unfold contractedEdge <;> infer_instance

theorem contracted_graph_is_exact :
    (∀ u v : Fin 5, representative u = representative v → u = v) ∧
    (∀ v : ContractedVertex cluster, ∃ u : Fin 5, representative u = v) ∧
    (∀ u v : Fin 5, quotientGraph.edge u v = true ↔
      contractedEdge originalGraph cluster (representative u) (representative v)) := by
  refine ⟨by decide, ?_, by decide⟩
  intro v
  cases v with
  | none => exact ⟨2, rfl⟩
  | some u =>
    obtain ⟨x, outside⟩ := u
    have valid : ∀ w : Fin 9, cluster w = false → w = 0 ∨ w = 1 ∨ w = 6 ∨ w = 7 := by decide
    rcases valid x outside with h | h | h | h <;> subst x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

abbrev Observation := (Bool × Bool × Bool) × Bool × Bool

/-- The existing quotient countermodel's treatment and outcome laws,
with two private fair coordinates appended to the representative. -/
def observe (useConjunction : Bool) (s : Theorem32Printed.Seed) : Observation :=
  let t := Theorem32Printed.clusterValue s
  let b := Theorem32Printed.treatment t s.u₁
  ((t.1, t.2, s.noiseQ₁), b, Theorem32Printed.outcome useConjunction b s)

theorem observations_agree (s : Theorem32Printed.Seed) : observe false s = observe true s := by
  rcases s with ⟨u₁, u₂, _, _, _, _, _⟩
  cases u₁ <;> cases u₂ <;> rfl

theorem observations_have_full_support : ∀ t₁ t₂ t₃ b a : Bool, ∃ i : Fin 128,
    observe false (Theorem32Printed.seed i) = ((t₁, t₂, t₃), b, a) := by decide +kernel

theorem observational_probabilities_agree (v : Observation) :
    Theorem32Printed.probability (fun s => observe false s == v) =
    Theorem32Printed.probability (fun s => observe true s == v) := by
  simp only [observations_agree]

theorem intervention_disagrees :
    Theorem32Printed.probability (Theorem32Printed.outcome false false) = 1 / 2 ∧
    Theorem32Printed.probability (Theorem32Printed.outcome true false) = 1 / 4 :=
  Theorem32Printed.intervention_disagrees

end

end OpenCausalScience.Papers.TikkaEtAl2023.Theorem32Standard
