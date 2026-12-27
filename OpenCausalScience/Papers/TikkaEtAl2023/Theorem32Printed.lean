module
public import OpenCausalScience.Graph.DSeparation
public import OpenCausalScience.Papers.TikkaEtAl2023.CComponentDefinition
public import OpenCausalScience.Probability.FiniteMass

/-! # Theorem 32 with Definition 29 as printed

The graph extends Figure 4(a) by adding an observed sink `q` and its
latent common parent `u₃` with `r`. There is also an arrow `e → q`.
The printed collider-path condition then links every observed pair.
- https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf
-/

namespace OpenCausalScience.Papers.TikkaEtAl2023.Theorem32Printed

open TransitClusters
open CComponentDefinition (SatisfiesPrintedPath SharesLatentParent)

@[expose] public section

/-- Vertex order `u₁, u₂, u₃, r, e, b, a, q`. -/
def extendedArrow (u v : Fin 8) : Bool :=
  (u == 0 && (v == 3 || v == 5)) ||
  (u == 1 && (v == 3 || v == 6)) ||
  (u == 2 && (v == 3 || v == 7)) ||
  (u == 3 && v == 4) || (u == 4 && (v == 5 || v == 7)) || (u == 5 && v == 6)

def extendedGraph : DAG 8 where
  edge := extendedArrow
  rank := Fin.val
  edge_increases := by
    have ordered : ∀ u v, extendedArrow u v = true → u.val < v.val := by decide
    exact ordered

def extendedObserved (v : Fin 8) : Bool := decide (v.val ≥ 3)

def extendedCluster (v : Fin 8) : Bool := v == 3 || v == 4

private theorem receiver_iff : ∀ r : Fin 8, Receiver extendedGraph extendedCluster r ↔ r = 3 := by
  unfold Receiver
  decide

private theorem emitter_iff : ∀ e : Fin 8, Emitter extendedGraph extendedCluster e ↔ e = 4 := by
  unfold Emitter
  decide

private theorem connected_from_receiver (v : Fin 8) :
    ConnectedBy (fun a b => extendedGraph.edge a b = true) 3 v := by
  have anyVertex : ∀ u : Fin 8,
      u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by decide
  have toEmitter : ConnectedBy (fun a b => extendedGraph.edge a b = true) 3 4 :=
    .extend (.refl _) (.inl rfl)
  have toTreatment : ConnectedBy (fun a b => extendedGraph.edge a b = true) 3 5 :=
    .extend toEmitter (.inl rfl)
  rcases anyVertex v with h | h | h | h | h | h | h | h <;> subst v
  · exact .extend (.refl _) (.inr rfl)
  · exact .extend (.refl _) (.inr rfl)
  · exact .extend (.refl _) (.inr rfl)
  · exact .refl _
  · exact toEmitter
  · exact toTreatment
  · exact .extend toTreatment (.inl rfl)
  · exact .extend toEmitter (.inl rfl)

/-- The extended graph has the same transit cluster `{r,e}`. -/
theorem is_transit_cluster : TransitCluster extendedGraph extendedCluster where
  connected u v := (connected_from_receiver u).reverse.append (connected_from_receiver v)
  nonempty := ⟨3, rfl⟩
  sameParents r s hr hs _ _ := by
    rw [(receiver_iff r).mp hr, (receiver_iff s).mp hs]
  sameChildren e f he hf _ _ := by
    rw [(emitter_iff e).mp he, (emitter_iff f).mp hf]
  reachesBoundary u hu := by
    have inPair : ∀ v : Fin 8, extendedCluster v = true → v = 3 ∨ v = 4 := by decide
    rcases inPair u hu with h | h <;> subst u
    · exact ⟨3, .inl ((receiver_iff 3).mpr rfl), .refl _⟩
    · exact ⟨4, .inr ((emitter_iff 4).mpr rfl), .refl _⟩
  receiverReachesEmitter _ r hr := by
    have same := (receiver_iff r).mp hr
    subst r
    exact ⟨4, (emitter_iff 4).mpr rfl, .inr (.single rfl)⟩
  emitterReachedFromReceiver _ e he := by
    have same := (emitter_iff e).mp he
    subst e
    exact ⟨3, (receiver_iff 3).mpr rfl, .inr (.single rfl)⟩

/-- The emitter is observed and the treatment and outcome are observed
vertices outside the cluster. Every latent vertex is a two-child root. -/
theorem query_and_emitter_conditions :
    extendedCluster 5 = false ∧ extendedCluster 6 = false ∧
    extendedObserved 5 = true ∧ extendedObserved 6 = true ∧
    (∀ e, Emitter extendedGraph extendedCluster e → extendedObserved e = true) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro e he
  rw [(emitter_iff e).mp he]
  rfl

theorem latents_are_two_child_roots : ∀ u, extendedObserved u = false →
    (∀ v, extendedGraph.edge v u = false) ∧
    (List.finRange 8 |>.filter (extendedGraph.edge u)).length = 2 := by decide

/-- The common latent parent of `r` and `v`, for `v` in `{b,a,q}`. -/
def spokeParent (v : Fin 8) : Fin 8 :=
  if v == 5 then 0 else if v == 6 then 1 else 2

def witnessFromEmitter (v : Fin 8) : List (Fin 8) :=
  if v == 3 then [4, 5, 0, 3]
  else if v == 5 then [4, 7, 2, 3, 0, 5]
  else [4, 5, 0, 3, spokeParent v, v]

def extendedWitness (u v : Fin 8) : List (Fin 8) :=
  if u == 4 then witnessFromEmitter v
  else if v == 4 then (witnessFromEmitter u).reverse
  else if u == 3 then [3, spokeParent v, v]
  else if v == 3 then [u, spokeParent u, 3]
  else [u, spokeParent u, 3, spokeParent v, v]

/-- The entire original graph qualifies as a c-component by the path
condition in the printed Definition 29. -/
theorem all_observed_pairs_satisfy_printed_path : ∀ u v : Fin 8,
    extendedObserved u = true → extendedObserved v = true → u ≠ v →
    SatisfiesPrintedPath extendedGraph extendedObserved u v (extendedWitness u v) := by
  unfold SatisfiesPrintedPath
  decide

/-- The three graph cuts needed for the do-calculus derivation. -/
def cutArrows (incoming outgoing : List (Fin 8)) : DAG 8 where
  edge u v := extendedGraph.edge u v && !(incoming.contains v || outgoing.contains u)
  rank := extendedGraph.rank
  edge_increases u v edge := extendedGraph.edge_increases u v (Bool.and_eq_true_iff.mp edge).1

/-- In `G_bar(b)`, `e` is not an ancestor of `b`. Rule 3 therefore also
cuts the incoming arrows of `e` when adding `do(e)` to `P_b(a)`. -/
theorem rule3_separation :
    (¬ (cutArrows [5] []).DirectedWalk 4 5) ∧
    (cutArrows [5, 4] []).dSeparated 6 4 [5] = some true := by
  refine ⟨?_, by decide⟩
  intro walk
  have noIncoming : ∀ u, (cutArrows [5] []).edge u 5 = false := by decide
  cases walk with
  | single last => exact absurd last (by simp [noIncoming])
  | extend _ last => exact absurd last (by simp [noIncoming])

/-- Rule 2 exchanges `do(b)` and observing `b` in the regime `do(e)`. -/
theorem rule2_separation : (cutArrows [4] [5]).dSeparated 6 5 [4] = some true := by decide

/-- Adjustment by `r` identifies the joint response of `(a,b)` to `do(e)`. -/
theorem adjustment_separations :
    (cutArrows [] [4]).dSeparated 4 5 [3] = some true ∧
    (cutArrows [] [4]).dSeparated 4 6 [3] = some true := by decide

/-- Vertex order `u₁, u₂, u₃, t, b, a, q` in the contracted graph. -/
def reducedArrow (u v : Fin 7) : Bool :=
  (u == 0 && (v == 3 || v == 4)) ||
  (u == 1 && (v == 3 || v == 5)) ||
  (u == 2 && (v == 3 || v == 6)) ||
  (u == 3 && (v == 4 || v == 6)) || (u == 4 && v == 5)

def reducedGraph : DAG 7 where
  edge := reducedArrow
  rank := Fin.val
  edge_increases := by
    have ordered : ∀ u v, reducedArrow u v = true → u.val < v.val := by decide
    exact ordered

def reducedObserved (v : Fin 7) : Bool := decide (v.val ≥ 3)

/-- The outer hedge on `{t,b,a}` has the arrows `t → b → a` and
bidirected edges `t ↔ b` and `t ↔ a`. The inner hedge is `{a}`. -/
theorem reduced_hedge_edges :
    reducedGraph.edge 3 4 = true ∧ reducedGraph.edge 4 5 = true ∧
    SharesLatentParent reducedGraph reducedObserved 3 4 ∧
    SharesLatentParent reducedGraph reducedObserved 3 5 :=
  ⟨rfl, rfl, ⟨rfl, rfl, by decide, 0, rfl, rfl, rfl⟩, ⟨rfl, rfl, by decide, 1, rfl, rfl, rfl⟩⟩

def representative (v : Fin 7) : ContractedVertex extendedCluster :=
  if v == 0 then some ⟨0, rfl⟩
  else if v == 1 then some ⟨1, rfl⟩
  else if v == 2 then some ⟨2, rfl⟩
  else if v == 3 then none
  else if v == 4 then some ⟨5, rfl⟩
  else if v == 5 then some ⟨6, rfl⟩
  else some ⟨7, rfl⟩

local instance (u v : ContractedVertex extendedCluster) :
    Decidable (contractedEdge extendedGraph extendedCluster u v) := by
  cases u <;> cases v <;> unfold contractedEdge <;> infer_instance

/-- An exact relabeling of the graph obtained by Definition 1. -/
theorem contracted_graph_is_exact :
    (∀ u v : Fin 7, representative u = representative v → u = v) ∧
    (∀ v : ContractedVertex extendedCluster, ∃ u : Fin 7, representative u = v) ∧
    (∀ u v : Fin 7, reducedGraph.edge u v = true ↔
      contractedEdge extendedGraph extendedCluster (representative u) (representative v)) := by
  refine ⟨by decide, ?_, by decide⟩
  intro v
  cases v with
  | none => exact ⟨3, rfl⟩
  | some u =>
    obtain ⟨x, outside⟩ := u
    have valid : ∀ w : Fin 8, extendedCluster w = false →
        w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by decide
    rcases valid x outside with h | h | h | h | h | h <;> subst x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩

/-- The seven independent fair bits in the contracted countermodel pair.
Each noise bit used by `a` and `q` is a conjunction of two of these bits. -/
structure Seed where
  u₁ : Bool
  u₂ : Bool
  u₃ : Bool
  noiseA₁ : Bool
  noiseA₂ : Bool
  noiseQ₁ : Bool
  noiseQ₂ : Bool

def clusterValue (s : Seed) : Bool × Bool := (s.u₁ ^^ s.u₂, s.u₃)

def treatment (t : Bool × Bool) (u₁ : Bool) : Bool := t.1 ^^ u₁

def outcome (useConjunction b : Bool) (s : Seed) : Bool :=
  let noise := s.noiseA₁ && s.noiseA₂
  noise ^^ (if useConjunction then b && !s.u₂ else b ^^ s.u₂)

def sink (t : Bool × Bool) (s : Seed) : Bool :=
  (t.1 && s.u₃) ^^ (s.noiseQ₁ && s.noiseQ₂)

abbrev Observation := (Bool × Bool) × Bool × Bool × Bool

def observe (useConjunction : Bool) (s : Seed) : Observation :=
  let t := clusterValue s
  let b := treatment t s.u₁
  (t, b, outcome useConjunction b s, sink t s)

/-- Both models make the same observation at every exogenous assignment. -/
theorem observations_agree (s : Seed) : observe false s = observe true s := by
  rcases s with ⟨u₁, u₂, _, _, _, _, _⟩
  cases u₁ <;> cases u₂ <;> rfl

def seed (i : Fin 128) : Seed where
  u₁ := i.val.testBit 0
  u₂ := i.val.testBit 1
  u₃ := i.val.testBit 2
  noiseA₁ := i.val.testBit 3
  noiseA₂ := i.val.testBit 4
  noiseQ₁ := i.val.testBit 5
  noiseQ₂ := i.val.testBit 6

/-- Uniform weighting over the seven independent fair bits. -/
def probability (event : Seed → Bool) : Rat :=
  Probability.FiniteMass.mass (List.finRange 128) (fun _ => 1 / 128) (fun i => event (seed i))

/-- Every observed cell has positive probability under the uniform seeds. -/
theorem observations_have_full_support : ∀ t₁ t₂ b a q : Bool, ∃ i : Fin 128,
    observe false (seed i) = ((t₁, t₂), b, a, q) := by decide +kernel

theorem observational_probabilities_agree (value : Observation) :
    probability (fun s => observe false s == value) =
      probability (fun s => observe true s == value) := by
  simp only [observations_agree]

/-- Exact disagreement on the target randomization `do(b = 0)`. -/
theorem intervention_disagrees :
    probability (outcome false false) = 1 / 2 ∧
    probability (outcome true false) = 1 / 4 := by decide +kernel

end

end OpenCausalScience.Papers.TikkaEtAl2023.Theorem32Printed
