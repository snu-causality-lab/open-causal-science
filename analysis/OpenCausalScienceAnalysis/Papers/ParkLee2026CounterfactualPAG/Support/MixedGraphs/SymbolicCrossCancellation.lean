import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SymbolicFactorCancellation

/-! Only numerator–denominator comparisons are needed for exact
cancellation. Predicates on the same side may have additional coincidences. -/

namespace CtfLean.SymbolicFactorCancellation

open WorldTerms FiniteExogenous ComparisonCongruence ComparisonEquivalence ComparisonResponsePredicates

universe u v w
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable {Alphabet : Var → Type w}

local notation "TermEvent" => Event (Value := Value) (graph := graph)
local notation "EventPair" => Pair (Value := Value) (graph := graph)
local notation "Predicate" => ResponseState Alphabet graph → Prop

def crossPairs (left right : List TermEvent) : List EventPair :=
  left.flatMap fun lhs => right.map (fun rhs => (lhs, rhs))

private theorem pair_mem_crossPairs {left right : List TermEvent} {first second : TermEvent}
    (firstPresent : first ∈ left) (secondPresent : second ∈ right) :
    (first, second) ∈ crossPairs left right :=
  List.mem_flatMap.mpr ⟨first, firstPresent, List.mem_map.mpr ⟨second, secondPresent, rfl⟩⟩

variable [Fintype Var] [∀ x, Fintype (Value x)]

private theorem representative_of_mem_labels (factors events : List TermEvent)
    (listed : ∀ event ∈ events, event ∈ factors) {value : Label factors}
    (member : value ∈ labels factors events listed) :
    ∃ (event : TermEvent) (inEvents : event ∈ events),
      Quotient.mk (factorSetoid factors) ⟨event, listed event inEvents⟩ = value := by
  change value ∈ events.attach.map (fun event => Quotient.mk (factorSetoid factors)
    ⟨event.val, listed event.val event.property⟩) at member
  obtain ⟨event, _, same⟩ := List.mem_map.mp member
  exact ⟨event.val, event.property, same⟩

noncomputable section
open Classical

private theorem image_count_of_unique {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A → B) (s : Multiset A) (a : A)
    (unique : ∀ b ∈ s, f a = f b → a = b) : (s.map f).count (f a) = s.count a := by
  rw [Multiset.count_map, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl (fun b hb =>
    propext ⟨unique b hb, congrArg f⟩)

/-- Multiset intersection only tests equality across its two inputs. -/
private theorem map_inter_of_cross_injective {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A → B)
    (left right : Multiset A) (cross : ∀ a ∈ left, ∀ b ∈ right, f a = f b → a = b) :
    (left ∩ right).map f = left.map f ∩ right.map f := by
  ext result
  by_cases leftMem : result ∈ left.map f
  · by_cases rightMem : result ∈ right.map f
    · obtain ⟨a, ha, sameLeft⟩ := Multiset.mem_map.mp leftMem
      obtain ⟨b, hb, sameRight⟩ := Multiset.mem_map.mp rightMem
      have same := cross a ha b hb (sameLeft.trans sameRight.symm)
      subst b
      subst result
      have leftUnique (c : A) (hc : c ∈ left) (same : f a = f c) : a = c :=
        (cross c hc a hb same.symm).symm
      have rightUnique (c : A) (hc : c ∈ right) (same : f a = f c) : a = c :=
        cross a ha c hc same
      have bothUnique (c : A) (hc : c ∈ left ∩ right) : f a = f c → a = c :=
        leftUnique c (Multiset.mem_inter.mp hc).1
      rw [image_count_of_unique f _ a bothUnique, Multiset.count_inter, Multiset.count_inter,
        image_count_of_unique f left a leftUnique, image_count_of_unique f right a rightUnique]
    · have absent : result ∉ (left ∩ right).map f := fun member =>
        rightMem (Multiset.mem_of_le (Multiset.map_le_map Multiset.inter_le_right) member)
      simp only [Multiset.count_eq_zero_of_notMem absent, Multiset.count_inter,
        Multiset.count_eq_zero_of_notMem rightMem, min_zero]
  · have absent : result ∉ (left ∩ right).map f := fun member =>
      leftMem (Multiset.mem_of_le (Multiset.map_le_map Multiset.inter_le_left) member)
    simp only [Multiset.count_eq_zero_of_notMem absent, Multiset.count_inter,
      Multiset.count_eq_zero_of_notMem leftMem, zero_min]

private theorem map_sub_of_cross_injective {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A → B)
    (left right : Multiset A) (cross : ∀ a ∈ left, ∀ b ∈ right, f a = f b → a = b) :
    (left - right).map f = left.map f - right.map f := by
  have symbolic := congrArg (Multiset.map f) (Multiset.sub_add_inter left right)
  rw [Multiset.map_add, map_inter_of_cross_injective f left right cross] at symbolic
  exact add_right_cancel (symbolic.trans (Multiset.sub_add_inter (left.map f) (right.map f)).symm)

/-- The exact cross-pair comparison bound suffices. Subtraction is evaluated
with its original multiplicities, even if labels within one side coalesce. -/
theorem interpret_cross_cancellation_above_threshold [∀ x, Fintype (Alphabet x)]
    (left right : List TermEvent) (names : (x : Var) → Value x → Alphabet x)
    (preserves : PreservesNames (left ++ right) names)
    (room : ∀ x, collectionThreshold (crossPairs left right) x ≤ Fintype.card (Alphabet x)) :
    let run := interpret (left ++ right) names preserves
    let leftPredicates : Multiset Predicate := left.map (responsePredicate names)
    let rightPredicates : Multiset Predicate := right.map (responsePredicate names)
    ((leftLabels left right - rightLabels left right).map run = leftPredicates - rightPredicates) ∧
    ((rightLabels left right - leftLabels left right).map run = rightPredicates - leftPredicates) ∧
    ((leftLabels left right ∩ rightLabels left right).map run = leftPredicates ∩ rightPredicates) := by
  dsimp only
  let run := interpret (left ++ right) names preserves
  have cross (a : Label (left ++ right)) (ha : a ∈ leftLabels left right)
      (b : Label (left ++ right)) (hb : b ∈ rightLabels left right) (same : run a = run b) : a = b := by
    obtain ⟨lhs, inLeft, rfl⟩ := representative_of_mem_labels (left ++ right) left
      (fun _ => List.mem_append_left right) ha
    obtain ⟨rhs, inRight, rfl⟩ := representative_of_mem_labels (left ++ right) right
      (fun _ => List.mem_append_right left) hb
    apply Quotient.sound
    exact (equivalent_iff_equal_response_predicates (lhs, rhs) names
      (preserves.injectiveOnPair (List.mem_append_left right inLeft) (List.mem_append_right left inRight))
      (fun x => (pairThreshold_le_collectionThreshold (pair_mem_crossPairs inLeft inRight) x).trans
        (room x))).mpr same
  have reverse (b : Label (left ++ right)) (hb : b ∈ rightLabels left right)
      (a : Label (left ++ right)) (ha : a ∈ leftLabels left right) (same : run b = run a) : b = a :=
    (cross a ha b hb same.symm).symm
  have leftEq := map_labels (left ++ right) left (fun _ => List.mem_append_left right) names preserves
  have rightEq := map_labels (left ++ right) right (fun _ => List.mem_append_right left) names preserves
  exact ⟨(map_sub_of_cross_injective run (leftLabels left right) (rightLabels left right) cross).trans
      (congrArg₂ (fun (l r : Multiset Predicate) => l - r) leftEq rightEq),
    (map_sub_of_cross_injective run (rightLabels left right) (leftLabels left right) reverse).trans
      (congrArg₂ (fun (l r : Multiset Predicate) => l - r) rightEq leftEq),
    (map_inter_of_cross_injective run (leftLabels left right) (rightLabels left right) cross).trans
      (congrArg₂ (fun (l r : Multiset Predicate) => l ∩ r) leftEq rightEq)⟩

#print axioms interpret_cross_cancellation_above_threshold

end
end CtfLean.SymbolicFactorCancellation
