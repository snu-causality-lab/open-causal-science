import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryKernelCombination
import Mathlib.Order.Preorder.Finite

/-! The strict-predecessor weight recurrence and principal-ideal
assembly at one full assignment, as in eq:polynomial-ideal-weights. -/

namespace CtfLean.PAGPrincipalIdealWeights

open scoped BigOperators
open PAGOrdinaryKernelCombination

variable {P : Type} [Fintype P] [PartialOrder P]

def Downward (A : Finset P) : Prop :=
  ∀ x y, x ≤ y → y ∈ A → x ∈ A

noncomputable def principal (p : P) : Finset P :=
  open Classical in Finset.univ.filter (· ≤ p)

noncomputable def strictPredecessors (p : P) : Finset P :=
  open Classical in Finset.univ.filter (· < p)

@[simp] theorem mem_principal {p q : P} : q ∈ principal p ↔ q ≤ p := by
  classical
  simp [principal]

@[simp] theorem mem_strictPredecessors {p q : P} : q ∈ strictPredecessors p ↔ q < p := by
  classical
  simp [strictPredecessors]

theorem principal_downward (p : P) : Downward (principal p) :=
  fun _ _ order member => mem_principal.mpr (order.trans (mem_principal.mp member))

theorem strictPredecessors_downward (p : P) : Downward (strictPredecessors p) :=
  fun _ _ order member => mem_strictPredecessors.mpr (lt_of_le_of_lt order (mem_strictPredecessors.mp member))

private theorem predecessors_card_strict {q p : P} (earlier : q < p) :
    (strictPredecessors q).card < (strictPredecessors p).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun a member => mem_strictPredecessors.mpr ((mem_strictPredecessors.mp member).trans earlier), ?_⟩
  intro equal
  exact (lt_irrefl q) (mem_strictPredecessors.mp (equal.symm ▸ mem_strictPredecessors.mpr earlier))

/-- The input is the table of recovered principal-ideal cells.
The recursion uses strict predecessors only. -/
noncomputable def weight (F : P → ℝ) (p : P) : ℝ :=
  F p / ∏ q ∈ (strictPredecessors p).attach, weight F q.val
termination_by (strictPredecessors p).card
decreasing_by
  classical
  exact predecessors_card_strict (mem_strictPredecessors.mp q.property)

theorem weight_eq (F : P → ℝ) (p : P) :
    weight F p = F p / ∏ q ∈ strictPredecessors p, weight F q := by
  classical
  rw [weight.eq_1, Finset.prod_attach]

variable [DecidableEq P]

/-- The cross-product identity and strict positivity assemble every
downset from the extracted principal-ideal cells. -/
theorem principal_ideal_weights_recover_downset (Q : Finset P → ℝ)
    (empty : Q ∅ = 1) (positive : ∀ S, Downward S → 0 < Q S)
    (combines : ∀ A B, Downward A → Downward B → Q (A ∪ B) * Q (A ∩ B) = Q A * Q B)
    (F : P → ℝ) (extracts : ∀ p, F p = Q (principal p))
    (S : Finset P) (down : Downward S) : Q S = ∏ p ∈ S, weight F p := by
  classical
  revert down
  refine Finset.strongInductionOn S ?_
  intro S ih down
  rcases S.eq_empty_or_nonempty with isEmpty | occupied
  · simpa only [isEmpty, Finset.prod_empty] using empty
  obtain ⟨p, maximal⟩ := S.exists_maximal occupied
  have remains : Downward (S.erase p) := by
    intro x y order member
    obtain ⟨other, within⟩ := Finset.mem_erase.mp member
    refine Finset.mem_erase.mpr ⟨?_, down x y order within⟩
    intro same
    subst x
    exact other (le_antisymm (maximal.2 within order) order)
  have adds : S.erase p ∪ principal p = S := by
    ext x
    rw [Finset.mem_union, Finset.mem_erase, mem_principal]
    exact ⟨fun member => member.elim And.right (fun order => down _ _ order maximal.1),
      fun member => if same : x = p then .inr (same ▸ le_rfl) else .inl ⟨same, member⟩⟩
  have shares : S.erase p ∩ principal p = strictPredecessors p := by
    ext x
    rw [Finset.mem_inter, Finset.mem_erase, mem_principal, mem_strictPredecessors]
    exact ⟨fun ⟨⟨different, _⟩, below⟩ => lt_of_le_of_ne below different,
      fun below => ⟨⟨ne_of_lt below, down _ _ (le_of_lt below) maximal.1⟩, le_of_lt below⟩⟩
  have sub : strictPredecessors p ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x member => down _ _ (le_of_lt (mem_strictPredecessors.mp member)) maximal.1,
        fun equal => (lt_irrefl p) (mem_strictPredecessors.mp (equal.symm ▸ maximal.1))⟩
  have product := combines (S.erase p) (principal p) remains (principal_downward p)
  rw [adds, shares] at product
  calc
    Q S = Q (S.erase p) * Q (principal p) / Q (strictPredecessors p) :=
      (eq_div_iff (ne_of_gt (positive _ (strictPredecessors_downward p)))).mpr product
    _ = (∏ i ∈ S.erase p, weight F i) * weight F p := by
      rw [ih _ (Finset.erase_ssubset maximal.1) remains,
        ih _ sub (strictPredecessors_downward p)]
      conv_rhs => rw [weight_eq F p, extracts p]
      exact mul_div_assoc _ _ _
    _ = ∏ i ∈ S, weight F i := Finset.prod_erase_mul _ _ maximal.1

#print axioms weight_eq
#print axioms principal_ideal_weights_recover_downset

end CtfLean.PAGPrincipalIdealWeights
