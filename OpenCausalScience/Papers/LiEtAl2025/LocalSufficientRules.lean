module
public import OpenCausalScience.Graph.MSeparation

/-! # Exact-oracle sufficient rules for LSAS

The three positive conclusions use the corresponding global rules
of Entner, Hoyer and Spirtes (2013), Theorem 2, as premises.
Restricting the domain of witnesses and conditioning sets leaves
those positive conclusions valid. R2(i) has no witness argument.
The paper's locality and necessity claims are separate obligations.
Sources: https://proceedings.mlr.press/v31/entner13a.html
and https://proceedings.neurips.cc/paper_files/paper/2025/file/b43a0e8a35b1c044b18cd843b9771915-Paper-Conference.pdf
-/

namespace OpenCausalScience.Papers.LiEtAl2025.LocalSufficientRules

@[expose] public section

variable {V : Type}

structure GlobalRules (ci : V → V → List V → Prop) (x y : V)
    (eligible : List V → Prop) (witnessEligible : V → List V → Prop)
    (validAdjustment : List V → Prop) (noEffect : Prop) : Prop where
  r1 : ∀ s z, eligible z → witnessEligible s z →
    ¬ ci s y z → ci s y (x :: z) → validAdjustment z
  r2i : ∀ z, eligible z → ci x y z → noEffect
  r2ii : ∀ s z, eligible z → witnessEligible s z →
    ¬ ci s x z → ci s y z → noEffect

inductive Outcome (V : Type)
  | adjustment (z : List V)
  | zero

inductive LocalRule (ci : V → V → List V → Prop) (x y : V)
    (blanketSet : List V → Prop) (blanketWitness : V → List V → Prop) :
    Outcome V → Prop
  | r1 {s z} : blanketSet z → blanketWitness s z →
      ¬ ci s y z → ci s y (x :: z) → LocalRule ci x y blanketSet blanketWitness (.adjustment z)
  | r2i {z} : blanketSet z → ci x y z → LocalRule ci x y blanketSet blanketWitness .zero
  | r2ii {s z} : blanketSet z → blanketWitness s z →
      ¬ ci s x z → ci s y z → LocalRule ci x y blanketSet blanketWitness .zero

theorem local_rule_sound {ci : V → V → List V → Prop} {x y : V}
    {eligible : List V → Prop} {witnessEligible : V → List V → Prop}
    {blanketSet : List V → Prop} {blanketWitness : V → List V → Prop}
    {validAdjustment : List V → Prop} {noEffect : Prop}
    (global : GlobalRules ci x y eligible witnessEligible validAdjustment noEffect)
    (sets : ∀ z, blanketSet z → eligible z)
    (witnesses : ∀ s z, blanketWitness s z → witnessEligible s z)
    {outcome : Outcome V} (rule : LocalRule ci x y blanketSet blanketWitness outcome) :
    match outcome with
    | .adjustment z => validAdjustment z
    | .zero => noEffect := by
  cases rule with
  | r1 set witness dependent independent =>
    exact global.r1 _ _ (sets _ set) (witnesses _ _ witness) dependent independent
  | r2i set independent => exact global.r2i _ (sets _ set) independent
  | r2ii set witness dependent independent =>
    exact global.r2ii _ _ (sets _ set) (witnesses _ _ witness) dependent independent

def graph (directed spouse : List (Fin 4 × Fin 4)) : MarkedGraph 4 :=
  .ofAscending fun u v =>
    if directed.contains (u, v) then some (false, true)
    else if spouse.contains (u, v) then some (true, true)
    else none

def emptyAdjustmentGraph : MarkedGraph 4 := graph [(0, 1), (1, 2)] []

set_option maxRecDepth 4096 in
theorem r1_accepts_empty_conditioning :
    emptyAdjustmentGraph.mConnected 0 2 0 = true ∧
    emptyAdjustmentGraph.mConnected 0 2 2 = false := by
  decide

def isolatedTreatmentGraph : MarkedGraph 4 := graph [(1, 2)] []

set_option maxRecDepth 4096 in
theorem r2i_has_no_witness_requirement :
    isolatedTreatmentGraph.mConnected 0 2 0 = false := by
  decide

def shieldedColliderGraph : MarkedGraph 4 := graph [(0, 1), (1, 2)] [(1, 3), (2, 3)]

set_option maxRecDepth 4096 in
/-- In the Appendix D.4 review example, only 0 is nonadjacent to 3.
The candidate path 0,1,2,3 lacks the parent arrow 1 → 3 required
for a discriminating path. R2(ii) nonetheless applies with 0 and ∅. -/
theorem shielded_collider_review :
    (∀ v : Fin 4, v ≠ 0 → v ≠ 3 →
      shieldedColliderGraph.adjacent v 3 = true) ∧
    shieldedColliderGraph.directed 1 3 = false ∧
    shieldedColliderGraph.mConnected 0 2 0 = true ∧
    shieldedColliderGraph.mConnected 0 3 0 = false := by
  decide

end
end OpenCausalScience.Papers.LiEtAl2025.LocalSufficientRules
