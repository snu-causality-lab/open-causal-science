module
public import OpenCausalScience.Graph.DirectedEdgeEdit
public import OpenCausalScience.Papers.LauritzenEtAl1990.AncestralElimination

/-! # Ancestor reduction for dynamic sequential plans

Tian, UAI 2008, §4, Assumption 1, Theorem 1 and Equations (13)–(16).
The latent vertices remain explicit in the DAG. Policy kernels read only
the action's value and its observed pre-action inputs. The proof derives
the ancestral marginal in the manipulated DAG and removes the policy
product from the sum over latent coordinates. The conditional claim on
identification compares models with the same observed joint law.
Source: https://proceedings.mlr.press/r6/tian08a.html
-/

namespace OpenCausalScience.Papers.Tian2008.PolicyReduction

open LauritzenEtAl1990.KernelElimination
open LauritzenEtAl1990.CoordinateSummation
open LauritzenEtAl1990.AncestralElimination
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {A : Type} {G : DAG n} {states : List A}

/-- The DAG supplied by the plan gives the policy inputs at action
vertices and retains the original inputs at other vertices. The rank
witness for this DAG enforces acyclicity of all replacements together. -/
structure Plan (G : DAG n) (states : List A) where
  action : Fin n → Bool
  outcome : Fin n → Bool
  latent : Fin n → Bool
  manipulated : DAG n
  actionObserved : ∀ v, action v = true → latent v = false
  outcomeObserved : ∀ v, outcome v = true → latent v = false
  outcomeNotAction : ∀ v, outcome v = true → action v = false
  incomingUnchanged : ∀ u v, action v = false → manipulated.edge u v = G.edge u v
  observedPolicyInputs : ∀ u v, action v = true → manipulated.edge u v = true →
    latent u = false ∧ outcome u = false ∧ ¬ G.DirectedWalk v u
  policyValue : Fin n → State n A → Rat
  policyLocal : ∀ v, action v = true → ∀ x y,
    (∀ u, Family manipulated v u → x u = y u) → policyValue v x = policyValue v y
  policyNormalized : ∀ v, action v = true → ∀ x,
    sumOver states (fun a => policyValue v (assign x v a)) = 1

namespace Plan

variable (π : Plan G states)

def kernels (K : Kernels G states) : Kernels π.manipulated states where
  value v x := if π.action v then π.policyValue v x else K.value v x
  readsFamily v x y agree := by
    cases action : π.action v with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply K.readsFamily
      intro u scope
      apply agree u
      unfold Family at scope ⊢
      rwa [π.incomingUnchanged u v action]
    | true =>
      simp only [ite_true]
      exact π.policyLocal v action x y agree
  normalized v x := by
    cases action : π.action v with
    | false => simpa only [action, Bool.false_eq_true, ite_false] using K.normalized v x
    | true => simpa only [action, ite_true] using π.policyNormalized v action x

noncomputable section

/-- Reflexive ancestors of the outcome in the manipulated graph. -/
def retained (v : Fin n) : Bool := by
  classical
  exact decide (∃ y, π.outcome y = true ∧ π.manipulated.ancestor v y)

theorem retained_eq_true_iff (v : Fin n) :
    π.retained v = true ↔ ∃ y, π.outcome y = true ∧ π.manipulated.ancestor v y := by
  classical
  exact decide_eq_true_iff

theorem outcome_retained (v : Fin n) (isOutcome : π.outcome v = true) :
    π.retained v = true :=
  (π.retained_eq_true_iff v).mpr ⟨v, isOutcome, .inl rfl⟩

theorem retained_parent (u v : Fin n) (edge : π.manipulated.edge u v = true)
    (inside : π.retained v = true) : π.retained u = true := by
  obtain ⟨y, target, ancestor⟩ := (π.retained_eq_true_iff v).mp inside
  exact (π.retained_eq_true_iff u).mpr ⟨y, target, DAG.ancestor_of_edge edge ancestor⟩

/-- Observed random coordinates in the reduced atomic kernel, namely
`Y ∪ Z_D`. All other observed coordinates are set by intervention. -/
def reducedObserved (v : Fin n) : Bool := π.retained v && !π.latent v && !π.action v

def covariate (v : Fin n) : Bool := !π.action v && !π.outcome v && !π.latent v

theorem reducedObserved_iff (v : Fin n) :
    π.reducedObserved v = true ↔
      π.outcome v = true ∨ (π.retained v = true ∧ π.covariate v = true) := by
  unfold reducedObserved covariate
  cases outcome : π.outcome v with
  | false => simp [Bool.and_left_comm, Bool.and_comm]
  | true => simp [π.outcome_retained v outcome, π.outcomeObserved v outcome,
      π.outcomeNotAction v outcome]

def retainedNodes : List (Fin n) := (List.finRange n).filter π.retained
def omittedNodes : List (Fin n) := (List.finRange n).filter (fun v => !π.retained v)
def latentNodes : List (Fin n) := (List.finRange n).filter π.latent
def retainedLatents : List (Fin n) := π.latentNodes.filter π.retained
def omittedLatents : List (Fin n) := π.latentNodes.filter (fun v => !π.retained v)
def nonOutcomes : List (Fin n) := (List.finRange n).filter (fun v => !π.outcome v)
def retainedNonOutcomes : List (Fin n) := π.nonOutcomes.filter π.retained

/-- Coordinates in the outer sum in Eq. (15), namely `X_D ∪ Z_D`. -/
def retainedObservedNonOutcomes : List (Fin n) :=
  π.retainedNonOutcomes.filter (fun v => !π.latent v)

theorem mem_retainedObservedNonOutcomes (v : Fin n) :
    v ∈ π.retainedObservedNonOutcomes ↔
      (π.retained v = true ∧ π.action v = true) ∨ (π.retained v = true ∧ π.covariate v = true) := by
  have explicit : v ∈ π.retainedObservedNonOutcomes ↔
      (π.outcome v = false ∧ π.retained v = true) ∧ π.latent v = false := by
    simp [retainedObservedNonOutcomes, retainedNonOutcomes, nonOutcomes]
    grind
  rw [explicit]
  constructor
  · rintro ⟨⟨noY, kept⟩, observed⟩
    cases action : π.action v with
    | false => exact .inr ⟨kept, by simp [covariate, action, noY, observed]⟩
    | true => exact .inl ⟨kept, rfl⟩
  · rintro (⟨kept, action⟩ | ⟨kept, cov⟩)
    · have noY : π.outcome v = false := Bool.eq_false_iff.mpr (fun y =>
        Bool.false_ne_true ((π.outcomeNotAction v y).symm.trans action))
      exact ⟨⟨noY, kept⟩, π.actionObserved v action⟩
    · have parts : (π.action v = false ∧ π.outcome v = false) ∧ π.latent v = false := by
        simpa only [covariate, Bool.and_eq_true, Bool.not_eq_true'] using cov
      exact ⟨⟨parts.1.2, kept⟩, parts.2⟩

def qNodes : List (Fin n) := (List.finRange n).filter (fun v => π.latent v || π.reducedObserved v)

/-- Equation (13) at the observed random set in Theorem 1. Omit the
natural mechanism of each intervened observed vertex and sum all latent
coordinates. Its table is indexed by values of the observed vertices. -/
def reducedQ (K : Kernels G states) : State n A → Rat :=
  marginalize states (density K π.qNodes) π.latentNodes

def policyWeight (x : State n A) : Rat :=
  productOver (π.retainedNodes.filter π.action) (fun v => π.policyValue v x)

def policyOutcomeMass (K : Kernels G states) : State n A → Rat :=
  marginalize states (density (π.kernels K) (List.finRange n)) π.nonOutcomes

private theorem outside_not_outcome :
    π.nonOutcomes.filter (fun v => !π.retained v) = π.omittedNodes := by
  unfold nonOutcomes omittedNodes
  simp only [List.filter_filter]
  apply List.filter_congr
  intro v _
  cases h : π.outcome v with
  | false => simp
  | true => simp [π.outcome_retained v h]

private theorem latent_not_outcome :
    π.retainedNonOutcomes.filter π.latent = π.retainedLatents := by
  unfold retainedNonOutcomes nonOutcomes retainedLatents latentNodes
  simp only [List.filter_filter]
  apply List.filter_congr
  intro v _
  cases h : π.outcome v with
  | false => simp [Bool.and_comm]
  | true => simp [π.outcomeObserved v h]

private theorem omitted_latents :
    π.qNodes.filter (fun v => !π.retained v) = π.omittedLatents := by
  unfold omittedLatents latentNodes qNodes
  simp only [List.filter_filter]
  apply List.filter_congr
  intro v _
  cases h : π.retained v <;> simp [reducedObserved, h]

private theorem remaining_qNodes :
    π.qNodes.filter π.retained = π.retainedNodes.filter (fun v => !π.action v) := by
  unfold qNodes retainedNodes
  simp only [List.filter_filter]
  apply List.filter_congr
  intro v _
  cases retained : π.retained v <;> cases action : π.action v
  · simp [reducedObserved, retained, action]
  · simp [reducedObserved, retained, action]
  · cases latent : π.latent v <;> simp [reducedObserved, retained, action, latent]
  · simp [reducedObserved, retained, action, π.actionObserved v action]

private theorem q_product_unaffected (K : Kernels G states) :
    density K π.qNodes = density (π.kernels K) π.qNodes := by
  funext x
  unfold density
  apply product_congr
  intro v member
  have inQ := (List.mem_filter.mp member).2
  have noAction : π.action v = false := by
    cases action : π.action v with
    | false => rfl
    | true => simp [reducedObserved, action, π.actionObserved v action] at inQ
  simp [kernels, noAction]

private theorem q_reduced_sum (K : Kernels G states) :
    π.reducedQ K = marginalize states
      (density (π.kernels K) (π.qNodes.filter π.retained)) π.retainedLatents := by
  have partition : (π.omittedLatents ++ π.retainedLatents).Perm π.latentNodes := by
    simpa only [omittedLatents, retainedLatents, Bool.not_not] using
      List.filter_append_perm (fun v => !π.retained v) π.latentNodes
  have unique : π.qNodes.Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have eliminate := marginalize_omitted (π.kernels K) π.qNodes π.retained unique
    π.retained_parent π.omittedLatents (by rw [π.omitted_latents])
  rw [reducedQ, π.q_product_unaffected K,
    ← marginalize_perm states _ partition, marginalize_append, eliminate]

private theorem retained_product_split (K : Kernels G states) :
    density (π.kernels K) π.retainedNodes = fun x =>
      density (π.kernels K) (π.qNodes.filter π.retained) x * π.policyWeight x := by
  funext x
  unfold density policyWeight
  rw [product_partition π.retainedNodes π.action, π.remaining_qNodes, Rat.mul_comm]
  congr 1
  apply product_congr
  intro v member
  simp [kernels, (List.mem_filter.mp member).2]

private theorem weight_ignores_latent (u : Fin n) (actual : u ∈ π.retainedLatents)
    (x : State n A) (value : A) :
    π.policyWeight (assign x u value) = π.policyWeight x := by
  have latent := (List.mem_filter.mp (List.mem_filter.mp actual).1).2
  unfold policyWeight
  apply product_congr
  intro v hv
  have action := (List.mem_filter.mp hv).2
  apply π.policyLocal v action
  intro coord scope
  have other : coord ≠ u := by
    intro equal
    subst coord
    have contradiction : π.latent u = false :=
      scope.elim (fun same => same ▸ π.actionObserved v action)
        (fun edge => (π.observedPolicyInputs u v action edge).1)
    simp [contradiction] at latent
  simp [assign, other]

/-- Equations (15)–(16) for normalized finite local kernels. The ancestral
products and both reindexings are derived from the input DAGs. -/
theorem policy_mass_eq_reducedQ (K : Kernels G states) :
    π.policyOutcomeMass K =
      marginalize states (fun x => π.policyWeight x * π.reducedQ K x)
        π.retainedObservedNonOutcomes := by
  have outside : (π.omittedNodes ++ π.retainedNonOutcomes).Perm π.nonOutcomes := by
    simpa only [retainedNonOutcomes, π.outside_not_outcome, Bool.not_not] using
      List.filter_append_perm (fun v => !π.retained v) π.nonOutcomes
  have inside : (π.retainedLatents ++ π.retainedObservedNonOutcomes).Perm π.retainedNonOutcomes := by
    simpa only [retainedObservedNonOutcomes, π.latent_not_outcome] using
      List.filter_append_perm π.latent π.retainedNonOutcomes
  have eliminate := marginalize_omitted (π.kernels K) (List.finRange n) π.retained
    (List.nodup_finRange _) π.retained_parent π.omittedNodes (List.Perm.refl _)
  have combine :
      marginalize states (density (π.kernels K) π.retainedNodes) π.retainedLatents =
        fun x => π.policyWeight x * π.reducedQ K x := by
    rw [π.retained_product_split K,
      marginalize_mul_fixed states _ _ _ π.weight_ignores_latent, π.q_reduced_sum K]
    funext x
    exact Rat.mul_comm ..
  rw [policyOutcomeMass, ← marginalize_perm states _ outside, marginalize_append,
    eliminate, ← marginalize_perm states _ inside, marginalize_append]
  change marginalize states
    (marginalize states (density (π.kernels K) π.retainedNodes) π.retainedLatents)
    π.retainedObservedNonOutcomes = _
  rw [combine]

def observedJoint (K : Kernels G states) : State n A → Rat :=
  marginalize states (density K (List.finRange n)) π.latentNodes

/-- Identification here means uniqueness from the observed law among
models on the stated graph, with the same prespecified plan. -/
def Identified (query : Kernels G states → State n A → Rat) : Prop :=
  ∀ first second, π.observedJoint first = π.observedJoint second → query first = query second

/-- Theorem 1, the sufficient direction. Equal reduced atomic kernels
give equal policy effects via the common known policy kernels. -/
theorem identified_policy_of_identified_reducedQ (identified : π.Identified π.reducedQ) :
    π.Identified π.policyOutcomeMass := by
  intro first second observed
  rw [π.policy_mass_eq_reducedQ first, π.policy_mass_eq_reducedQ second,
    identified first second observed]

end
end Plan
end
end OpenCausalScience.Papers.Tian2008.PolicyReduction
