module
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Papers.Evans2016.DAGProjection
public import OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
public import OpenCausalScience.Papers.YvernesEtAl2025.RuleThreeMonotonicity

/-! # Observed hard interventions and latent projection

Theorem 1, Lemma 1, and Appendix E.4 of Liu et al.,
arXiv:2612.10686v1. A hard intervention on observed vertices preserves a
projected arrow exactly when its head survives. A projected bidirected
edge survives exactly when neither endpoint is targeted. The proof uses
the directed latent paths and common latent ancestors in Evans's
projection. On the resulting ADMG, a same-regime separating set and
incident arrowheads at both endpoints imply original nonadjacency.

Source: https://arxiv.org/pdf/2612.10686v1#page=5
-/

namespace OpenCausalScience.Papers.LiuEtAl2026MILCS.InterventionProjection

open Evans2016.MarginalizedDAG Evans2016.MarginalizedDAG.MDAG
open Evans2016.DAGProjection (edge_project_ofDAG_iff bidirected_project_ofDAG_iff)
open HauserBuhlmann2012.InterventionalEquivalence (cutIncoming cut_edge_iff Conservative)
open YvernesEtAl2025.RuleThreeMonotonicity (mutilate keepsMarking)

@[expose] public section

variable {n : Nat}

private theorem latent_path_after_cut {D : DAG n} {hidden target : Fin n → Bool}
    (untreated : ∀ v, hidden v = true → target v = false) {a b : Fin n} :
    (ofDAG (cutIncoming D target)).LatentPath hidden a b ↔
      (ofDAG D).LatentPath hidden a b ∧ target b = false := by
  constructor
  · intro path
    induction path with
    | arrow edge =>
      obtain ⟨original, headFree⟩ := cut_edge_iff.mp edge
      exact ⟨.arrow original, headFree⟩
    | extend _ interior edge ih =>
      obtain ⟨original, headFree⟩ := cut_edge_iff.mp edge
      exact ⟨.extend ih.1 interior original, headFree⟩
  · rintro ⟨path, headFree⟩
    induction path with
    | arrow edge => exact .arrow (cut_edge_iff.mpr ⟨edge, headFree⟩)
    | extend _ interior edge ih =>
      exact .extend (ih (untreated _ interior)) interior (cut_edge_iff.mpr ⟨edge, headFree⟩)

private theorem hidden_untreated {keep target : Fin n → Bool}
    (observedTargets : ∀ v, target v = true → keep v = true)
    (v : Fin n) (hidden : (!keep v) = true) : target v = false := by
  cases ht : target v
  · rfl
  · simp [observedTargets v ht] at hidden

/-- Projection of the cut DAG preserves exactly the arrows of the
original projection whose head is not assigned. -/
theorem directed_projection_after_cut (D : DAG n) (keep target : Fin n → Bool)
    (observedTargets : ∀ v, target v = true → keep v = true) (u v : Fin n) :
    ((ofDAG (cutIncoming D target)).project keep).edge u v ↔
      ((ofDAG D).project keep).edge u v ∧ target v = false := by
  rw [edge_project_ofDAG_iff, edge_project_ofDAG_iff]
  have path := latent_path_after_cut (D := D) (a := u) (b := v)
    (hidden_untreated observedTargets)
  constructor
  · rintro ⟨keptU, keptV, projected⟩
    obtain ⟨original, headFree⟩ := path.mp projected
    exact ⟨⟨keptU, keptV, original⟩, headFree⟩
  · rintro ⟨⟨keptU, keptV, original⟩, headFree⟩
    exact ⟨keptU, keptV, path.mpr ⟨original, headFree⟩⟩

/-- Projection of the cut DAG preserves exactly the bidirected edges
of the original projection whose two heads are not assigned. -/
theorem bidirected_projection_after_cut (D : DAG n) (keep target : Fin n → Bool)
    (observedTargets : ∀ v, target v = true → keep v = true) (u v : Fin n) :
    ((ofDAG (cutIncoming D target)).project keep).Bidirected u v ↔
      ((ofDAG D).project keep).Bidirected u v ∧ target u = false ∧ target v = false := by
  rw [bidirected_project_ofDAG_iff, bidirected_project_ofDAG_iff]
  have path (a b : Fin n) := latent_path_after_cut (D := D) (a := a) (b := b)
    (hidden_untreated observedTargets)
  constructor
  · rintro ⟨different, keptU, keptV, a, hidden, toU, toV⟩
    obtain ⟨originalU, uFree⟩ := (path a u).mp toU
    obtain ⟨originalV, vFree⟩ := (path a v).mp toV
    exact ⟨⟨different, keptU, keptV, a, hidden, originalU, originalV⟩, uFree, vFree⟩
  · rintro ⟨⟨different, keptU, keptV, a, hidden, toU, toV⟩, uFree, vFree⟩
    exact ⟨different, keptU, keptV, a, hidden, (path a u).mpr ⟨toU, uFree⟩,
      (path a v).mpr ⟨toV, vFree⟩⟩

/-- The directed-edge survival step of Theorem 1. Each parent or child
edge appears in a regime in which its head's variable is not targeted. -/
theorem projected_arrow_survives (D : DAG n) (keep : Fin n → Bool)
    (targets : List (Fin n → Bool))
    (observedTargets : ∀ target ∈ targets, ∀ v, target v = true → keep v = true)
    (conservative : Conservative targets) {u v : Fin n}
    (arrow : ((ofDAG D).project keep).edge u v) :
    ∃ target ∈ targets, ((ofDAG (cutIncoming D target)).project keep).edge u v := by
  obtain ⟨target, present, headFree⟩ := conservative v
  exact ⟨target, present, (directed_projection_after_cut D keep target
    (observedTargets target present) u v).mpr ⟨arrow, headFree⟩⟩

def cutHeads (G : MixedGraph n) (target : Fin n → Bool) : MixedGraph n :=
  mutilate G target (fun _ => false)

/-- The ADMG part of Appendix E.4, Lemma 4. A genuine arrowhead in a
particular regime is evidence that the incident vertex was not targeted. -/
theorem untreated_of_incident_head {G : MixedGraph n} {target : Fin n → Bool}
    {x u : Fin n} {mark : Bool}
    (incident : (cutHeads G target).edge x true u mark = true) :
    target x = false := by
  cases mark <;> cases hx : target x <;>
    simp [cutHeads, mutilate, keepsMarking, hx] at incident ⊢

/-- The graph step in Lemma 1. The incident arrowheads need not be on
the adjacencies being tested. Both heads and the separation must refer
to the same cut ADMG. -/
theorem nonadjacent_of_regime_separation {G : MixedGraph n} {target given : Fin n → Bool}
    {x y neighborX neighborY : Fin n} {markX markY : Bool}
    (headX : (cutHeads G target).edge x true neighborX markX = true)
    (headY : (cutHeads G target).edge y true neighborY markY = true)
    (separated : (cutHeads G target).mSeparated (· == x) (· == y) given = true) :
    ∀ a b, G.edge x a y b = false := by
  have freeX := untreated_of_incident_head headX
  have freeY := untreated_of_incident_head headY
  intro a b
  cases h : G.edge x a y b
  · rfl
  · have kept : (cutHeads G target).edge x a y b = true := by
      cases a <;> cases b <;> simp [cutHeads, mutilate, keepsMarking, freeX, freeY, h]
    have walk : (cutHeads G target).WalkConnected (· == x) (· == y) given :=
      ⟨(y, b), (y, b), ⟨x, a, by simp, kept⟩, .refl _, by simp⟩
    exact ((MixedGraph.m_separated_iff_no_walk _ _ _ _).mp separated walk).elim

def latentFork : DAG 3 where
  edge u v := (u == 0) && (v != 0)
  rank := Fin.val
  edge_increases := by decide

def observed (v : Fin 3) : Bool := v != 0

def singletonRegimes : List (Fin 3 → Bool) := [(· == 1), (· == 2)]

private theorem regimes_observed :
    ∀ target ∈ singletonRegimes, ∀ v, target v = true → observed v = true := by
  simp only [singletonRegimes, List.mem_cons, List.not_mem_nil, or_false]
  rintro target (rfl | rfl)
  · decide
  · decide

/-- A latent parent of both observed vertices induces a bidirected edge.
The two singleton interventions are conservative and destroy that edge
in every regime. Theorem 1's parent-and-child claim concerns arrows. -/
theorem conservative_regimes_can_erase_bidirected_edge :
    Conservative singletonRegimes ∧
    ((ofDAG latentFork).project observed).Bidirected 1 2 ∧
    ∀ target ∈ singletonRegimes,
      ¬ ((ofDAG (cutIncoming latentFork target)).project observed).Bidirected 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases same : v = (1 : Fin 3)
    · exact ⟨(· == 2), by simp [singletonRegimes], by simp [same]⟩
    · exact ⟨(· == 1), by simp [singletonRegimes], by simp [same]⟩
  · apply (bidirected_project_ofDAG_iff latentFork observed 1 2).mpr
    exact ⟨by decide, rfl, rfl, 0, rfl, .arrow rfl, .arrow rfl⟩
  · intro target present after
    have intact := (bidirected_projection_after_cut latentFork observed target
      (regimes_observed target present) 1 2).mp after
    simp only [singletonRegimes, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact Bool.false_ne_true intact.2.1.symm
    · exact Bool.false_ne_true intact.2.2.symm

end

end OpenCausalScience.Papers.LiuEtAl2026MILCS.InterventionProjection
