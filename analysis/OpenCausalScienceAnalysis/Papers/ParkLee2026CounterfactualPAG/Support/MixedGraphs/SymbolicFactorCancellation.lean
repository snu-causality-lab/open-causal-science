import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonResponsePredicates
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedFactorCancellation
import Mathlib.Data.Fintype.Sum

/-! Cancel factor lists once by mutual ground entailment. On sufficiently
large domains this is exactly cancellation of the actual response predicates. -/

namespace CtfLean.SymbolicFactorCancellation

open WorldTerms FiniteExogenous Congruence ComparisonCongruence ComparisonEquivalence
open ComparisonResponsePredicates NormalizedFactorCancellation

universe u v w
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable {Alphabet : Var → Type w}

local notation "TermEvent" => Event (Value := Value) (graph := graph)
local notation "EventPair" => Pair (Value := Value) (graph := graph)
local notation "Predicate" => ResponseState Alphabet graph → Prop

def comparisonPairs (factors : List TermEvent) : List EventPair :=
  factors.flatMap fun first => factors.map (fun second => (first, second))

theorem pair_mem_comparisonPairs {factors : List TermEvent} {first second : TermEvent}
    (firstPresent : first ∈ factors) (secondPresent : second ∈ factors) :
    (first, second) ∈ comparisonPairs factors :=
  List.mem_flatMap.mpr ⟨first, firstPresent, List.mem_map.mpr ⟨second, secondPresent, rfl⟩⟩

/-- Preserve all names shared by the factor collections, allowing the
unused values of each input alphabet to be assigned arbitrarily. -/
def PreservesNames (factors : List TermEvent) (names : (x : Var) → Value x → Alphabet x) : Prop :=
  ∀ x (a b : Value x),
    (∃ first ∈ factors, Appears first (.constant x a)) →
    (∃ second ∈ factors, Appears second (.constant x b)) →
    names x a = names x b → a = b

private theorem occurs_in_collection {factors : List TermEvent} {first second : TermEvent}
    (firstPresent : first ∈ factors) (secondPresent : second ∈ factors)
    {x : Var} {a : Value x} (present : Present first second (.constant x a)) :
    ∃ factor ∈ factors, Appears factor (.constant x a) := by
  obtain ⟨atom, member, occurrence⟩ := present
  rcases List.mem_append.mp member with inFirst | inSecond
  · exact ⟨first, firstPresent, atom, inFirst, occurrence⟩
  · exact ⟨second, secondPresent, atom, inSecond, occurrence⟩

theorem PreservesNames.injectiveOnPair {factors : List TermEvent}
    {names : (x : Var) → Value x → Alphabet x} (preserves : PreservesNames factors names)
    {first second : TermEvent} (firstPresent : first ∈ factors) (secondPresent : second ∈ factors) :
    InjectiveOnNames first second names :=
  fun x a b pa pb same => preserves x a b (occurs_in_collection firstPresent secondPresent pa)
    (occurs_in_collection firstPresent secondPresent pb) same

/-- Soundness of mutual entailment has no bound on the target domain. -/
theorem responsePredicate_eq_of_equivalent {first second : TermEvent}
    (names : (x : Var) → Value x → Alphabet x) (preserves : InjectiveOnNames first second names)
    (same : EquivalentByClosure first second) : responsePredicate names first = responsePredicate names second := by
  funext tables
  apply propext
  exact ⟨closureEntails_sound first second names (tableModel Alphabet graph) tables preserves same.1,
    closureEntails_sound second first names (tableModel Alphabet graph) tables
      (names_injective_swap preserves) same.2⟩

variable [Fintype Var] [∀ x, Fintype (Value x)]

theorem equivalent_transitive {first middle last : TermEvent}
    (firstMiddle : EquivalentByClosure first middle) (middleLast : EquivalentByClosure middle last) :
    EquivalentByClosure first last := by
  let pairs : List EventPair := [(first, middle), (middle, last), (first, last)]
  let Padded (x : Var) := Value x ⊕ Fin (collectionThreshold pairs x)
  let : ∀ x, Fintype (Padded x) := fun _ => inferInstance
  let names (x : Var) (a : Value x) : Padded x := Sum.inl a
  have targetRoom (x : Var) : collectionThreshold pairs x ≤ Fintype.card (Padded x) := by
    dsimp only [Padded]
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.le_add_left _ _
  have comparator (a b : TermEvent) (member : (a, b) ∈ pairs) :
      EquivalentByClosure a b ↔ responsePredicate names a = responsePredicate names b :=
    equivalent_iff_equal_response_predicates (a, b) names (fun _ _ _ _ _ eq => Sum.inl.inj eq)
      (fun x => (pairThreshold_le_collectionThreshold member x).trans (targetRoom x))
  exact (comparator first last (by simp [pairs])).mpr
    (((comparator first middle (by simp [pairs])).mp firstMiddle).trans
      ((comparator middle last (by simp [pairs])).mp middleLast))

abbrev OccurringFactor (factors : List TermEvent) := {event : TermEvent // event ∈ factors}

def factorSetoid (factors : List TermEvent) : Setoid (OccurringFactor factors) where
  r first second := EquivalentByClosure first.val second.val
  iseqv :=
    ⟨fun _ => ⟨Or.inr fun atom mem => .hypothesis atom mem,
       Or.inr fun atom mem => .hypothesis atom mem⟩,
      fun same => ⟨same.2, same.1⟩, fun ab bc => equivalent_transitive ab bc⟩

abbrev Label (factors : List TermEvent) := Quotient (factorSetoid factors)

theorem label_eq_iff (factors : List TermEvent) (first second : OccurringFactor factors) :
    Quotient.mk (factorSetoid factors) first = Quotient.mk (factorSetoid factors) second ↔
      EquivalentByClosure first.val second.val :=
  ⟨Quotient.exact, fun same => @Quotient.sound _ (factorSetoid factors) _ _ same⟩

/-- Resolve a symbolic factor label to its actual response-event predicate.
All representatives give the same result on every name-preserving domain. -/
def interpret (factors : List TermEvent) (names : (x : Var) → Value x → Alphabet x)
    (preserves : PreservesNames factors names) : Label factors → Predicate :=
  Quotient.lift (fun representative => responsePredicate names representative.val)
    (fun first second same => responsePredicate_eq_of_equivalent names
      (preserves.injectiveOnPair first.property second.property) same)

@[simp] theorem interpret_label (factors : List TermEvent) (names : (x : Var) → Value x → Alphabet x)
    (preserves : PreservesNames factors names) (event : TermEvent) (member : event ∈ factors) :
    interpret factors names preserves (Quotient.mk (factorSetoid factors) ⟨event, member⟩) =
      responsePredicate names event := rfl

theorem interpret_injective_above_threshold [∀ x, Fintype (Alphabet x)]
    (factors : List TermEvent) (names : (x : Var) → Value x → Alphabet x)
    (preserves : PreservesNames factors names)
    (room : ∀ x, collectionThreshold (comparisonPairs factors) x ≤ Fintype.card (Alphabet x)) :
    Function.Injective (interpret factors names preserves) := by
  intro first second
  induction first, second using Quotient.inductionOn₂ with
  | _ a b =>
    intro equal
    apply Quotient.sound
    exact (equivalent_iff_equal_response_predicates (a.val, b.val) names
      (preserves.injectiveOnPair a.property b.property)
      (fun x => (pairThreshold_le_collectionThreshold
        (pair_mem_comparisonPairs a.property b.property) x).trans (room x))).mpr equal

def labels (factors events : List TermEvent) (listed : ∀ event ∈ events, event ∈ factors) :
    Multiset (Label factors) :=
  (events.attach.map (fun event => Quotient.mk (factorSetoid factors)
    ⟨event.val, listed event.val event.property⟩) : List (Label factors))

theorem map_labels (factors events : List TermEvent) (listed : ∀ event ∈ events, event ∈ factors)
    (names : (x : Var) → Value x → Alphabet x) (preserves : PreservesNames factors names) :
    (labels factors events listed).map (interpret factors names preserves) =
      (events.map (responsePredicate names) : List Predicate) := by
  change ((events.attach.map (fun event => Quotient.mk (factorSetoid factors)
    ⟨event.val, listed event.val event.property⟩)).map (interpret factors names preserves) :
      Multiset Predicate) = _
  simp only [List.map_map, Function.comp_def, interpret_label, List.attach_map_val]

abbrev leftLabels (left right : List TermEvent) :=
  labels (left ++ right) left (fun _ => List.mem_append_left right)

abbrev rightLabels (left right : List TermEvent) :=
  labels (left ++ right) right (fun _ => List.mem_append_right left)

noncomputable section
open Classical

theorem map_sub_of_injective {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A → B) (injective : Function.Injective f)
    (left right : Multiset A) : (left - right).map f = left.map f - right.map f := by
  ext result
  by_cases fromImage : ∃ a, f a = result
  · obtain ⟨a, rfl⟩ := fromImage
    simp only [Multiset.count_map_eq_count' f _ injective, Multiset.count_sub]
  · have absent (events : Multiset A) : result ∉ events.map f := by
      intro member
      obtain ⟨a, _, same⟩ := Multiset.mem_map.mp member
      exact fromImage ⟨a, same⟩
    rw [Multiset.count_eq_zero_of_notMem (absent _), Multiset.count_sub,
      Multiset.count_eq_zero_of_notMem (absent _), Multiset.count_eq_zero_of_notMem (absent _)]

private theorem map_inter_of_injective {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A → B) (injective : Function.Injective f)
    (left right : Multiset A) : (left ∩ right).map f = left.map f ∩ right.map f := by
  ext result
  by_cases fromImage : ∃ a, f a = result
  · obtain ⟨a, rfl⟩ := fromImage
    simp only [Multiset.count_map_eq_count' f _ injective, Multiset.count_inter]
  · have absent (events : Multiset A) : result ∉ events.map f := by
      intro member
      obtain ⟨a, _, same⟩ := Multiset.mem_map.mp member
      exact fromImage ⟨a, same⟩
    rw [Multiset.count_eq_zero_of_notMem (absent _), Multiset.count_inter,
      Multiset.count_eq_zero_of_notMem (absent _), Multiset.count_eq_zero_of_notMem (absent _)]
    exact (min_self 0).symm

/-- The numerator residual, denominator residual, and common factors
are exactly the runtime predicate multisets. Multiplicities are retained. -/
theorem interpret_cancellation_above_threshold [∀ x, Fintype (Alphabet x)]
    (left right : List TermEvent) (names : (x : Var) → Value x → Alphabet x)
    (preserves : PreservesNames (left ++ right) names)
    (room : ∀ x, collectionThreshold (comparisonPairs (left ++ right)) x ≤ Fintype.card (Alphabet x)) :
    let run := interpret (left ++ right) names preserves
    let leftPredicates : Multiset Predicate := left.map (responsePredicate names)
    let rightPredicates : Multiset Predicate := right.map (responsePredicate names)
    ((leftLabels left right - rightLabels left right).map run = leftPredicates - rightPredicates) ∧
    ((rightLabels left right - leftLabels left right).map run = rightPredicates - leftPredicates) ∧
    ((leftLabels left right ∩ rightLabels left right).map run = leftPredicates ∩ rightPredicates) := by
  dsimp only
  have injective := interpret_injective_above_threshold (left ++ right) names preserves room
  let run := interpret (left ++ right) names preserves
  have leftEq := map_labels (left ++ right) left (fun _ => List.mem_append_left right) names preserves
  have rightEq := map_labels (left ++ right) right (fun _ => List.mem_append_right left) names preserves
  exact ⟨(map_sub_of_injective run injective (leftLabels left right) (rightLabels left right)).trans
      (congrArg₂ (fun (l r : Multiset Predicate) => l - r) leftEq rightEq),
    (map_sub_of_injective run injective (rightLabels left right) (leftLabels left right)).trans
      (congrArg₂ (fun (l r : Multiset Predicate) => l - r) rightEq leftEq),
    (map_inter_of_injective run injective (leftLabels left right) (rightLabels left right)).trans
      (congrArg₂ (fun (l r : Multiset Predicate) => l ∩ r) leftEq rightEq)⟩

/-- The symbolic decomposition into common and remaining products evaluates
correctly on every name-preserving domain, even when smaller domains have
extra semantic identities between distinct labels. -/
theorem interpreted_product_split {R : Type*} [CommMonoid R]
    (left right : List TermEvent) (names : (x : Var) → Value x → Alphabet x)
    (preserves : PreservesNames (left ++ right) names) (factor : Predicate → R) :
    let run := interpret (left ++ right) names preserves
    factorProduct factor (left.map (responsePredicate names) : List Predicate) =
      factorProduct (factor ∘ run) (leftLabels left right ∩ rightLabels left right) *
        factorProduct (factor ∘ run) (leftLabels left right - rightLabels left right) := by
  dsimp only
  rw [← map_labels (left ++ right) left (fun _ => List.mem_append_left right) names preserves]
  simpa only [factorProduct, Multiset.map_map] using
    product_inter_mul_sub (factor ∘ interpret (left ++ right) names preserves)
      (leftLabels left right) (rightLabels left right)

#print axioms responsePredicate_eq_of_equivalent
#print axioms interpret_injective_above_threshold
#print axioms interpret_cancellation_above_threshold
#print axioms interpreted_product_split

end
end CtfLean.SymbolicFactorCancellation
