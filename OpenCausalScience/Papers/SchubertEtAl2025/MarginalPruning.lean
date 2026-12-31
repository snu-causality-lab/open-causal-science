module
public import OpenCausalScience.Graph.MixedSeparation

/-! # Retention in the marginal round of SNAP

Schubert, Claassen and Magliacane (AISTATS 2025), Algorithm 1 at order zero
and Algorithm 3. The oracle uses active walks with empty conditioning.
A true arrow cannot acquire a head at its source: appending the arrow to
any marginally open walk introduces a noncollider.

Source: https://proceedings.mlr.press/v258/schubert25a.html
-/

namespace OpenCausalScience.Papers.SchubertEtAl2025.MarginalPruning

open MixedGraph

@[expose] public section

variable {n : Nat}

def Marginal (G : MixedGraph n) (x y : Fin n) : Prop :=
  G.WalkConnected (· == x) (· == y) (fun _ => false)

/-- The unshielded triple has the form other–source–side in the marginal
skeleton, with an empty separating set for other and side. -/
def EstimatedHead (G : MixedGraph n) (source other : Fin n) : Prop :=
  ∃ side, side ≠ other ∧ Marginal G side source ∧ ¬ Marginal G side other

def Forward (G : MixedGraph n) (source other : Fin n) : Prop :=
  Marginal G source other ∧ ¬ EstimatedHead G source other

def Retained (G : MixedGraph n) (targets : Fin n → Bool) (source : Fin n) : Prop :=
  ∃ target, targets target = true ∧ Reach (Forward G) source target

private theorem marginal_extend_arrow {G : MixedGraph n} {x u v : Fin n}
    (connected : Marginal G x u) (arrow : G.edge u false v true = true) :
    Marginal G x v := by
  obtain ⟨first, last, seed, reached, atU⟩ := connected
  have vertex : last.1 = u := eq_of_beq atU
  have edge : G.edge last.1 false v true = true := by simpa [vertex] using arrow
  have turn : G.openTurn (fun _ => false) last false := by simp [openTurn]
  exact ⟨first, (v, true), seed, .extend reached ⟨false, edge, turn⟩, beq_self_eq_true _⟩

/-- An oracle-preserving representative's arrows remain traversable after the
marginal collision orientations. -/
theorem arrow_retains_forward_mark {G H : MixedGraph n}
    (same : ∀ u v, Marginal G u v ↔ Marginal H u v) {u v : Fin n}
    (arrow : H.edge u false v true = true) : Forward G u v := by
  constructor
  · exact (same u v).mpr ⟨(v, true), (v, true), ⟨u, false, beq_self_eq_true _, arrow⟩,
      .refl _, beq_self_eq_true _⟩
  · rintro ⟨side, _, into, apart⟩
    exact apart ((same side v).mpr (marginal_extend_arrow ((same side u).mp into) arrow))

private theorem prepend {R : Fin n → Fin n → Prop} {u v w : Fin n}
    (edge : R u v) (path : Reach R v w) : Reach R u w := by
  induction path with
  | refl => exact .extend (.refl _) edge
  | extend _ last ih => exact .extend ih last

/-- SNAP(0) retains the parents of every retained vertex in any graph
with the same marginal independences. -/
theorem retained_parent_closed {G H : MixedGraph n}
    (same : ∀ u v, Marginal G u v ↔ Marginal H u v)
    {targets : Fin n → Bool} {u v : Fin n}
    (arrow : H.edge u false v true = true) (kept : Retained G targets v) :
    Retained G targets u := by
  obtain ⟨target, selected, path⟩ := kept
  exact ⟨target, selected, prepend (arrow_retains_forward_mark same arrow) path⟩

/-- Every possible ancestor in a marginally equivalent representative
survives the order-zero pruning round. -/
theorem retains_ancestors_of_targets {G H : MixedGraph n}
    (same : ∀ u v, Marginal G u v ↔ Marginal H u v)
    {targets : Fin n → Bool} {u v : Fin n}
    (selected : targets v = true)
    (ancestry : Reach (fun a b => H.edge a false b true = true) u v) :
    Retained G targets u := by
  have lift {a b : Fin n} (path : Reach (fun a b => H.edge a false b true = true) a b) :
      Reach (Forward G) a b := by
    induction path with
    | refl => exact .refl _
    | extend _ arrow ih => exact .extend ih (arrow_retains_forward_mark same arrow)
  exact ⟨v, selected, lift ancestry⟩

end
end OpenCausalScience.Papers.SchubertEtAl2025.MarginalPruning
