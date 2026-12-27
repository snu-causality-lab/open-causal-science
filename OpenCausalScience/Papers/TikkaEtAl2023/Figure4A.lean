module
public import OpenCausalScience.Papers.TikkaEtAl2023.TransitClusters

/-! # Figure 4(a)

The displayed DAG uses the vertex order `u₁, u₂, r, e, b, a`. The
cluster `{r, e}` satisfies Definition 4. A latent parent of `r`
witnesses failure of the plain condition in Definition 30.
- https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf
-/

namespace OpenCausalScience.Papers.TikkaEtAl2023.Figure4A

open TransitClusters

@[expose] public section

def arrow (u v : Fin 6) : Bool :=
  (u == 0 && (v == 2 || v == 4)) ||
  (u == 1 && (v == 2 || v == 5)) ||
  (u == 2 && v == 3) || (u == 3 && v == 4) || (u == 4 && v == 5)

def graph : DAG 6 where
  edge := arrow
  rank := Fin.val
  edge_increases := by
    have ordered : ∀ u v, arrow u v = true → u.val < v.val := by decide
    exact ordered

def cluster (v : Fin 6) : Bool := v == 2 || v == 3

def observed (v : Fin 6) : Bool := !(v == 0 || v == 1)

private theorem receiver_iff : ∀ r : Fin 6, Receiver graph cluster r ↔ r = 2 := by
  unfold Receiver
  decide

private theorem emitter_iff : ∀ e : Fin 6, Emitter graph cluster e ↔ e = 3 := by
  unfold Emitter
  decide

private theorem connected_from_receiver (v : Fin 6) :
    ConnectedBy (fun a b => graph.edge a b = true) 2 v := by
  have anyVertex : ∀ u : Fin 6, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by decide
  have toEmitter : ConnectedBy (fun a b => graph.edge a b = true) 2 3 :=
    .extend (.refl _) (.inl rfl)
  have toTreatment : ConnectedBy (fun a b => graph.edge a b = true) 2 4 :=
    .extend toEmitter (.inl rfl)
  rcases anyVertex v with h | h | h | h | h | h <;> subst v
  · exact .extend (.refl _) (.inr rfl)
  · exact .extend (.refl _) (.inr rfl)
  · exact .refl _
  · exact toEmitter
  · exact toTreatment
  · exact .extend toTreatment (.inl rfl)

/-- The two displayed vertices satisfy all five transit-cluster conditions. -/
theorem is_transit_cluster : TransitCluster graph cluster where
  connected u v := (connected_from_receiver u).reverse.append (connected_from_receiver v)
  nonempty := ⟨2, rfl⟩
  sameParents r s hr hs _ _ := by
    rw [(receiver_iff r).mp hr, (receiver_iff s).mp hs]
  sameChildren e f he hf _ _ := by
    rw [(emitter_iff e).mp he, (emitter_iff f).mp hf]
  reachesBoundary u hu := by
    have inPair : ∀ v : Fin 6, cluster v = true → v = 2 ∨ v = 3 := by decide
    rcases inPair u hu with h | h <;> subst u
    · exact ⟨2, .inl ((receiver_iff 2).mpr rfl), .refl _⟩
    · exact ⟨3, .inr ((emitter_iff 3).mpr rfl), .refl _⟩
  receiverReachesEmitter _ r hr := by
    have same := (receiver_iff r).mp hr
    subst r
    exact ⟨3, (emitter_iff 3).mpr rfl, .inr (.single rfl)⟩
  emitterReachedFromReceiver _ e he := by
    have same := (emitter_iff e).mp he
    subst e
    exact ⟨2, (receiver_iff 2).mpr rfl, .inr (.single rfl)⟩

/-- The first latent vertex is outside the cluster and is a parent of
its receiver. In particular the cluster fails the plain condition. -/
theorem latent_external_parent_of_receiver : ∃ u r : Fin 6,
    observed u = false ∧ cluster u = false ∧ Receiver graph cluster r ∧ graph.edge u r = true :=
  ⟨0, 2, rfl, rfl, (receiver_iff 2).mpr rfl, rfl⟩

end

end OpenCausalScience.Papers.TikkaEtAl2023.Figure4A
