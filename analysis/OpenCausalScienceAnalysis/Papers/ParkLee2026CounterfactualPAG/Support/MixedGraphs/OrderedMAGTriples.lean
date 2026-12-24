import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DiscriminatingPathTransfer

/-! Agreement on common discriminating paths implies agreement on
triples of every finite order in the sense of Ali–Richardson–Spirtes (2009). -/

namespace CtfLean.OrderedMAGTriples

open BowDownward LatentProjection MSeparation
open LEGMarkEquivalence DiscriminatingPathTransfer

variable {V : Type} {g h : Diagram V}

private def UnshieldedTriple (g : Diagram V) (x y z : V) : Prop :=
  GraphAdj g x y ∧ GraphAdj g y z ∧ x ≠ z ∧ ¬ GraphAdj g x z

/-- The cumulative form of Definition 3.11. A triple's order is the
least index at which it is admitted. The final triple may be reversed. -/
def OrderedAtMost (g : Diagram V) : Nat → V → V → V → Prop
  | 0, x, y, z => UnshieldedTriple g x y z
  | n + 1, x, y, z =>
    OrderedAtMost g n x y z ∨
      ∃ source before endpoint earlier,
        ((x = before ∧ z = endpoint) ∨ (x = endpoint ∧ z = before)) ∧
        Discriminates g source before y endpoint earlier ∧
        Triples (fun a b c => OrderedAtMost g n a b c ∧ TripleCollider g a b c)
          source (earlier ++ [before]) y

def HasOrder (g : Diagram V) (n : Nat) (x y z : V) : Prop :=
  OrderedAtMost g n x y z ∧ ∀ m < n, ¬ OrderedAtMost g m x y z

def ColliderWithOrder (g : Diagram V) (x y z : V) : Prop :=
  TripleCollider g x y z ∧ ∃ n, OrderedAtMost g n x y z

private theorem collider_reverses (graph : Diagram V) (x y z : V) :
    TripleCollider graph x y z ↔ TripleCollider graph z y x :=
  and_comm

private theorem bounded_order_transport (old : BaseMAG g) (new : BaseMAG h)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (unshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (common : AgreesOnDiscriminatedTriples g h)
    (n : Nat) : ∀ x y z, OrderedAtMost g n x y z →
      OrderedAtMost h n x y z ∧ (TripleCollider g x y z ↔ TripleCollider h x y z) := by
  induction n with
  | zero =>
    intro x y z ordered
    obtain ⟨left, right, distinct, nonadjacent⟩ := ordered
    have remoteNonadjacent : ¬ GraphAdj h x z := fun e => nonadjacent ((skeleton x z).mpr e)
    refine ⟨⟨(skeleton x y).mp left, (skeleton y z).mp right, distinct, remoteNonadjacent⟩, ?_⟩
    exact ⟨fun oldCollider => ((unshielded x y z).mp ⟨distinct, nonadjacent, oldCollider⟩).2.2,
      fun newCollider => ((unshielded x y z).mpr ⟨distinct, remoteNonadjacent, newCollider⟩).2.2⟩
  | succ n ih =>
    intro x y z ordered
    rcases ordered with smaller | ⟨source, before, endpoint, earlier, position, path, interior⟩
    · obtain ⟨remote, collider⟩ := ih x y z smaller
      exact ⟨.inl remote, collider⟩
    · have translated := Triples.imp (fun a b c requirement =>
        let moved := ih a b c requirement.1
        ⟨moved.1, moved.2.mp requirement.2⟩ :
          ∀ a b c, OrderedAtMost g n a b c ∧ TripleCollider g a b c →
            OrderedAtMost h n a b c ∧ TripleCollider h a b c) interior
      have prefixColliders := Triples.imp (fun _ _ _ h => h.2 :
        ∀ a b c, OrderedAtMost h n a b c ∧ TripleCollider h a b c → TripleCollider h a b c)
        translated
      have movedPath := discriminating_path_transfer old new skeleton unshielded common path prefixColliders
      refine ⟨.inr ⟨source, before, endpoint, earlier, position, movedPath, translated⟩, ?_⟩
      have statuses := common source before y endpoint earlier path movedPath
      rcases position with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact statuses
      · exact (collider_reverses g _ _ _).trans (statuses.trans (collider_reverses h _ _ _))

theorem bounded_order_agreement (old : BaseMAG g) (new : BaseMAG h)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (unshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (common : AgreesOnDiscriminatedTriples g h) (n : Nat) (x y z : V) :
    (OrderedAtMost g n x y z ↔ OrderedAtMost h n x y z) ∧
    (OrderedAtMost g n x y z → (TripleCollider g x y z ↔ TripleCollider h x y z)) := by
  have same := bounded_order_transport old new skeleton unshielded common n x y z
  have reverse := bounded_order_transport new old (fun a b => (skeleton a b).symm)
    (fun a b c => (unshielded a b c).symm)
    (fun s p c t earlier hPath gPath => (common s p c t earlier gPath hPath).symm) n x y z
  exact ⟨⟨fun witness => (same witness).1, fun witness => (reverse witness).1⟩,
    fun witness => (same witness).2⟩

theorem exact_order_agreement (old : BaseMAG g) (new : BaseMAG h)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (unshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (common : AgreesOnDiscriminatedTriples g h) (n : Nat) (x y z : V) :
    HasOrder g n x y z ↔ HasOrder h n x y z := by
  have matching m := (bounded_order_agreement old new skeleton unshielded common m x y z).1
  exact ⟨fun ⟨order, minimum⟩ =>
    ⟨(matching n).mp order, fun m below marked => minimum m below ((matching m).mpr marked)⟩,
    fun ⟨order, minimum⟩ =>
    ⟨(matching n).mpr order, fun m below marked => minimum m below ((matching m).mp marked)⟩⟩

theorem ordered_colliders_agree (old : BaseMAG g) (new : BaseMAG h)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (unshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (common : AgreesOnDiscriminatedTriples g h) (x y z : V) :
    ColliderWithOrder g x y z ↔ ColliderWithOrder h x y z := by
  constructor
  · rintro ⟨collider, n, ordered⟩
    have agrees := bounded_order_agreement old new skeleton unshielded common n x y z
    exact ⟨(agrees.2 ordered).mp collider, n, agrees.1.mp ordered⟩
  · rintro ⟨collider, n, newOrdered⟩
    have agrees := bounded_order_agreement old new skeleton unshielded common n x y z
    have oldOrdered := agrees.1.mpr newOrdered
    exact ⟨(agrees.2 oldOrdered).mpr collider, n, oldOrdered⟩

/-- The remaining global implication in Theorem 3.7. Its premise has
already been verified from the tests in Theorem 4.1. -/
def OrderedColliderSufficiency (V : Type) : Prop :=
  ∀ (g h : Diagram V), BaseMAG g → BaseMAG h →
    (∀ x y, GraphAdj g x y ↔ GraphAdj h x y) →
    (∀ x y z, ColliderWithOrder g x y z ↔ ColliderWithOrder h x y z) →
    MarkovEquivalent g h

theorem common_path_sufficiency_of_ordered_colliders (global : OrderedColliderSufficiency V) :
    CommonDiscriminatingPathCriterion V := by
  intro g h old new skeleton unshielded common
  exact global g h old new skeleton (ordered_colliders_agree old new skeleton unshielded common)

#print axioms bounded_order_agreement
#print axioms exact_order_agreement
#print axioms ordered_colliders_agree
#print axioms common_path_sufficiency_of_ordered_colliders

end CtfLean.OrderedMAGTriples
