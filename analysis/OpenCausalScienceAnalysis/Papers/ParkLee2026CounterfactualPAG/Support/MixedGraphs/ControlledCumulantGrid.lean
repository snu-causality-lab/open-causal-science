import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledCumulantMap

namespace CtfLean.ControlledCumulantMap

open WorldTerms FiniteExogenous CompleteMomentLabels
open scoped BigOperators

variable {V K : Type} [DecidableEq V] [Field K]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, DecidableEq (Value v)]

/-- A full row array depends only on the values of the block and its tail. -/
def Contextual (C : Finset V) (f : Valuation Value → K) : Prop :=
  ∀ x y : Valuation Value,
    (∀ v ∈ C, x v = y v) →
    (∀ p, Tail graph C p → x p = y p) → f x = f y

variable [∀ v, Fintype (Value v)]

/-- Each sink axis of the contextual array sums to zero. -/
def ZeroOnSinks (C : Finset V) (f : Valuation Value → K) : Prop :=
  ∀ (x : Valuation Value) (s : Subtype (Sink graph C)),
    (∑ a : Value s.val, f (Function.update x s.val a)) = 0

private theorem rowCoefficient_total {R A : Type} [Fintype A] [DecidableEq A]
    (reference : A) (row : R) (i : Index R reference) :
    (∑ a : A, rowCoefficient (K := K) reference row a i) = 0 := by
  simp only [rowCoefficient, Finset.sum_sub_distrib, indicator, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sub_self]

variable [Fintype V] [∀ v, Fintype (ResponseTable Value graph v)]

theorem blockMap_isContextual (reference : Valuation Value) (C : Finset V)
    (theta : ((v : ↥C) → Basis (graph := graph) reference v.val) → K) :
    Contextual (graph := graph) C (blockMap reference C theta) := by
  classical
  intro x y component tail
  have sameRow (v : ↥C) : rowAt (graph := graph) x v.val = rowAt (graph := graph) y v.val := by
    funext p hp
    exact tail p ⟨v.val, v.property, hp⟩
  unfold blockMap
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [sameRow v, component v.val v.property]

theorem blockMap_zeroOnSinks (reference : Valuation Value) (C : Finset V)
    (theta : ((v : ↥C) → Basis (graph := graph) reference v.val) → K) :
    ZeroOnSinks (graph := graph) C (blockMap reference C theta) := by
  classical
  intro x s
  let sC : ↥C := ⟨s.val, s.property.1⟩
  let onRow (x' : Valuation Value) (i : (v : ↥C) → Basis (graph := graph) reference v.val)
      (v : ↥C) : K :=
    rowCoefficient (reference v.val) (rowAt (graph := graph) x' v.val) (x' v.val) (i v)
  have stable (a : Value s.val) (v : ↥C) :
      rowAt (graph := graph) (Function.update x s.val a) v.val = rowAt (graph := graph) x v.val := by
    funext p edge
    apply Function.update_of_ne
    intro same
    subst p
    exact s.property.2 ⟨v.val, v.property, edge⟩
  have product_eq (a : Value s.val)
      (i : (v : ↥C) → Basis (graph := graph) reference v.val) :
      (∏ v : ↥C, onRow (Function.update x s.val a) i v) =
        rowCoefficient (reference s.val) (rowAt (graph := graph) x s.val) a (i sC) *
          ∏ v ∈ (Finset.univ : Finset ↥C).erase sC, onRow x i v := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sC)]
    congr 1
    · unfold onRow
      rw [stable]
      change rowCoefficient _ _ (Function.update x s.val a s.val) _ = _
      rw [Function.update_self]
    · apply Finset.prod_congr rfl
      intro v hv
      have different : v.val ≠ s.val := fun eq => (Finset.ne_of_mem_erase hv) (Subtype.ext eq)
      unfold onRow
      rw [stable, Function.update_of_ne different]
  change (∑ a : Value s.val, ∑ i, theta i * ∏ v : ↥C, onRow (Function.update x s.val a) i v) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.mul_sum]
  simp only [product_eq, ← Finset.sum_mul, rowCoefficient_total, zero_mul, mul_zero]

omit [∀ v, Fintype (ResponseTable Value graph v)] in
/-- Contextual arrays with the sink zero-sums are determined by the
non-reference corners. The induction fills reference entries one sink at a time. -/
theorem corner_determines_grid (reference : Valuation Value) (C : Finset V)
    (f g : Valuation Value → K)
    (contextualF : Contextual (graph := graph) C f)
    (contextualG : Contextual (graph := graph) C g)
    (zeroF : ZeroOnSinks (graph := graph) C f)
    (zeroG : ZeroOnSinks (graph := graph) C g)
    (onCorner : ∀ corner : Corner (graph := graph) reference C,
      f (cornerValuation reference C corner) = g (cornerValuation reference C corner)) :
    f = g := by
  classical
  let bad (x : Valuation Value) :=
    (Finset.univ : Finset (Subtype (Sink graph C))).filter (fun s => x s.val = reference s.val)
  funext x
  refine (measure (fun x : Valuation Value => (bad x).card)).wf.induction (C := fun x => f x = g x) x ?_
  intro x ih
  by_cases atCorner : ∀ s : Subtype (Sink graph C), x s.val ≠ reference s.val
  · let corner : Corner (graph := graph) reference C :=
      (fun s => ⟨x s.val, atCorner s⟩, fun p => x p.val)
    let y := cornerValuation reference C corner
    have tailAgreement (p : V) (member : Tail graph C p) : x p = y p :=
      (cornerValuation_tail reference C corner ⟨p, member⟩).symm
    have blockAgreement (v : V) (member : v ∈ C) : x v = y v := by
      by_cases hasChild : Tail graph C v
      · exact tailAgreement v hasChild
      · exact (cornerValuation_sink reference C corner ⟨v, member, hasChild⟩).symm
    rw [contextualF x y blockAgreement tailAgreement, contextualG x y blockAgreement tailAgreement]
    exact onCorner corner
  · have someReference : ∃ s : Subtype (Sink graph C), x s.val = reference s.val := by
      by_contra none
      exact atCorner (fun s isRef => none ⟨s, isRef⟩)
    obtain ⟨s, sRef⟩ := someReference
    have badMember : s ∈ bad x := by simp [bad, sRef]
    have oneFewer (a : Value s.val) (different : a ≠ reference s.val) :
        bad (Function.update x s.val a) = (bad x).erase s := by
      ext t
      by_cases ts : t = s
      · subst t
        simp [bad, different]
      · have vertexDiff : t.val ≠ s.val := fun eq => ts (Subtype.ext eq)
        simp [bad, ts, Function.update_of_ne vertexDiff]
    have smaller (a : Value s.val) (different : a ≠ reference s.val) :
        (bad (Function.update x s.val a)).card < (bad x).card := by
      rw [oneFewer a different]
      exact Finset.card_erase_lt_of_mem badMember
    have otherEq :
        (∑ a ∈ (Finset.univ : Finset (Value s.val)).erase (reference s.val),
            f (Function.update x s.val a)) =
          ∑ a ∈ (Finset.univ : Finset (Value s.val)).erase (reference s.val),
            g (Function.update x s.val a) := by
      apply Finset.sum_congr rfl
      intro a member
      exact ih _ (smaller a (Finset.ne_of_mem_erase member))
    have unchanged : Function.update x s.val (reference s.val) = x := by
      rw [← sRef, Function.update_eq_self]
    have hF := zeroF x s
    have hG := zeroG x s
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (reference s.val)),
      unchanged, otherEq] at hF
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (reference s.val)),
      unchanged] at hG
    exact add_right_cancel (hF.trans hG.symm)

/-- Exact range of the linear block map on complete arrays, including
reference-valued sink entries. -/
theorem blockMap_range_iff (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (C : Finset V) (f : Valuation Value → K) :
    f ∈ Set.range (blockMap (graph := graph) reference C) ↔
      Contextual (graph := graph) C f ∧ ZeroOnSinks (graph := graph) C f := by
  constructor
  · rintro ⟨theta, rfl⟩
    exact ⟨blockMap_isContextual reference C theta, blockMap_zeroOnSinks reference C theta⟩
  · intro hf
    let kappa (a : Corner (graph := graph) reference C) := f (cornerValuation reference C a)
    let theta := blockLift reference different C kappa
    refine ⟨theta, corner_determines_grid reference C _ _
      (blockMap_isContextual reference C theta) hf.1
      (blockMap_zeroOnSinks reference C theta) hf.2 ?_⟩
    exact block_right_inverse reference different C kappa

#print axioms blockMap_isContextual
#print axioms blockMap_zeroOnSinks
#print axioms corner_determines_grid
#print axioms blockMap_range_iff

end CtfLean.ControlledCumulantMap
