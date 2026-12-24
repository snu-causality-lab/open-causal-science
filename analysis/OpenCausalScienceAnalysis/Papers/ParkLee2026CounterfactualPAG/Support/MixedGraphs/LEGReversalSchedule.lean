import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGReversalSelector
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGReversalSpouses
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredReversalMaximality
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking
import Mathlib.Data.Finset.Card

/-! The Zhang–Spirtes reversal schedule. Each step fixes a different
directed orientation, preserves the spouse relation, and is legitimate. -/

namespace CtfLean.LEGReversalSchedule

open BowDownward LatentProjection MSeparation FiniteExogenous
open LEGMarkSelection LEGMarkSchedule CoveredMarkLegitimacy CoveredReversalPair
open LEGRanking LEGReversalSelector LEGReversalSpouses CoveredReversalMaximality InvariantMarkBalance

variable {V : Type} {g h : Diagram V}

/-- The forward schedule records genuine covered reversals. The reverse
side's MAG status follows from the local legality theorem at every step. -/
inductive CoveredReversalSequence : Diagram V → Diagram V → Prop
  | same (graph : Diagram V) : CoveredReversalSequence graph graph
  | step {graph target : Diagram V} {a b : V}
      (mag : BaseMAG graph) (cover : CoveredDirectedEdge graph a b)
      (aligned : target.directed b a)
      (tail : CoveredReversalSequence (reverseCoveredArrow graph a b) target) :
      CoveredReversalSequence graph target

theorem CoveredReversalSequence.bidirected_eq (path : CoveredReversalSequence g h) :
    g.bidirected = h.bidirected := by
  induction path with
  | same => rfl
  | step _ _ _ _ inductionHypothesis => exact inductionHypothesis

theorem CoveredReversalSequence.equivalent (path : CoveredReversalSequence g h) :
    MarkovEquivalent g h := by
  induction path with
  | same => exact fun _ _ _ _ _ _ => Iff.rfl
  | step mag cover _ _ inductionHypothesis =>
    exact MarkovEquivalent.trans (covered_reversal_legitimate mag cover).2 inductionHypothesis

theorem CoveredReversalSequence.end_mag (path : CoveredReversalSequence g h) (mag : BaseMAG g) :
    BaseMAG h := by
  induction path with
  | same => exact mag
  | step sourceMAG cover _ _ inductionHypothesis =>
    exact inductionHypothesis (covered_reverse_is_MAG sourceMAG cover)

noncomputable section
open Classical

private def differences (finite : Enumerated V) (g h : Diagram V) : Finset (V × V) :=
  ((Classical.choose finite).flatMap fun x => (Classical.choose finite).map fun y => (x, y)).toFinset.filter
    fun pair => Difference g h pair.1 pair.2

private theorem difference_mem (finite : Enumerated V) (g h : Diagram V) (x y : V) :
    (x,y) ∈ differences finite g h ↔ Difference g h x y := by
  have listed : (x, y) ∈ (Classical.choose finite).flatMap (fun x => (Classical.choose finite).map (fun y => (x,y))) :=
    List.mem_flatMap.mpr ⟨x, (Classical.choose_spec finite) x, List.mem_map.mpr ⟨y, (Classical.choose_spec finite) y, rfl⟩⟩
  simp [differences, listed]

private theorem reversing_difference_decreases (finite : Enumerated V) {a b : V}
    (before : Difference g h a b) (aligned : h.directed b a) :
    (differences finite (reverseCoveredArrow g a b) h).card < (differences finite g h).card := by
  have cutoff : differences finite (reverseCoveredArrow g a b) h ⊆
      (differences finite g h).erase (a,b) := by
    rintro ⟨x,y⟩ member
    have mismatch := (difference_mem finite (reverseCoveredArrow g a b) h x y).mp member
    rcases mismatch.1 with kept | ⟨rfl,rfl⟩
    · have other : (x,y) ≠ (a,b) := fun same =>
        kept.2 ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
      exact Finset.mem_erase.mpr ⟨other, (difference_mem finite g h x y).mpr ⟨kept.1,mismatch.2⟩⟩
    · exact (mismatch.2 aligned).elim
  exact (Finset.card_le_card cutoff).trans_lt
    (Finset.card_erase_lt_of_mem ((difference_mem finite g h a b).mpr before))

private theorem marked_edges_agree_of_no_difference (mag : BaseMAG g) (target : BaseMAG h)
    (equiv : MarkovEquivalent g h) (spouses : ∀ x y, Spouses g x y ↔ Spouses h x y)
    (empty : ¬ ∃ a b, Difference g h a b) : SameMarkedEdges g h := by
  have included {x y : V} (arrow : g.directed x y) : h.directed x y :=
    Classical.byContradiction fun missing => empty ⟨x,y,arrow,missing⟩
  refine ⟨?_, spouses⟩
  intro x y
  refine ⟨included, ?_⟩
  intro arrow
  rcases (equivalent_same_skeleton mag target equiv x y).mpr (.inl arrow) with present | reverse | pair
  · exact present
  · exact (target.acyclic x y arrow (.tail (.refl y) (included reverse))).elim
  · exact ((target.ancestral x y ((spouses x y).mp pair)).1 (.tail (.refl x) arrow)).elim

/-- LEG connectivity, with P1's invariant-head balance stated as a
graphical hypothesis. Raw bidirected-edge storage is allowed to differ
between endpoint diagrams representing the same spouse relation. -/
theorem sequence_between_invariant_spouse_mags
    (finite : Enumerated V) (mag : BaseMAG g) (target : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (balance : InvariantHeadBalance g)
    (invariant : InvariantSpouses g) (sameSpouses : ∀ x y, Spouses g x y ↔ Spouses h x y) :
    ∃ endpoint, SameMarkedEdges endpoint h ∧ CoveredReversalSequence g endpoint := by
  have run (n : Nat) : ∀ current : Diagram V,
      (differences finite current h).card = n → BaseMAG current →
      MarkovEquivalent g current → InvariantSpouses current →
      (∀ x y, Spouses current x y ↔ Spouses h x y) →
      ∃ endpoint, SameMarkedEdges endpoint h ∧ CoveredReversalSequence current endpoint := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current count currentMAG currentClass currentInvariant fixedSpouses
      have sameClass := MarkovEquivalent.trans (MarkovEquivalent.symm currentClass) equivalent
      by_cases nonempty : ∃ a b, Difference current h a b
      · obtain ⟨rank, ranked⟩ := finite_acyclic_has_ranking finite current
          (fun {_ _} arrow => currentMAG.acyclic _ _ arrow)
        obtain ⟨a,b,selected⟩ := choose_difference finite rank nonempty
        have backward := flips_of_difference currentMAG target sameClass fixedSpouses selected.differs
        have eqNeighbors := reversible_edge_equal_spouses mag balance currentMAG target currentClass equivalent
          currentInvariant selected.differs.1 backward
        have cover := selected_reversal_covered currentMAG target sameClass fixedSpouses ranked selected eqNeighbors
        let next := reverseCoveredArrow current a b
        obtain ⟨nextMAG, nextClass⟩ := covered_reversal_legitimate currentMAG cover
        have smaller : (differences finite next h).card < n :=
          count ▸ reversing_difference_decreases finite selected.differs backward
        obtain ⟨endpoint, correct, tail⟩ := ih _ smaller next rfl nextMAG
          (MarkovEquivalent.trans currentClass nextClass)
          (currentInvariant.transfer nextClass (fun _ _ => Iff.rfl)) fixedSpouses
        exact ⟨endpoint, correct, .step currentMAG cover ((correct.directed b a).mpr backward) tail⟩
      · exact ⟨current, marked_edges_agree_of_no_difference currentMAG target sameClass fixedSpouses nonempty,
          .same current⟩
  exact run _ g rfl mag (fun _ _ _ _ _ _ => Iff.rfl) invariant sameSpouses

theorem sequence_between_loyal_equivalents {base : Diagram V}
    (finite : Enumerated V) (first : LoyalEquivalent base g) (second : LoyalEquivalent base h)
    (balance : InvariantHeadBalance g) :
    ∃ endpoint, SameMarkedEdges endpoint h ∧ CoveredReversalSequence g endpoint := by
  have equivalent := MarkovEquivalent.trans (MarkovEquivalent.symm first.equivalent) second.equivalent
  have spouses (x y : V) : Spouses g x y ↔ Spouses h x y :=
    ⟨fun present => first.invariant x y present h second.mag second.equivalent,
      fun present => second.invariant x y present g first.mag first.equivalent⟩
  exact sequence_between_invariant_spouse_mags finite first.mag second.mag equivalent balance
    (loyal_invariant_spouses first) spouses

private theorem same_marks_eq_of_stored_spouses (same : SameMarkedEdges g h)
    (sameStorage : g.bidirected = h.bidirected) : g = h := by
  have sameArrows : g.directed = h.directed := funext fun x => funext fun y => propext (same.directed x y)
  cases g
  cases h
  cases sameArrows
  cases sameStorage
  rfl

/-- With the common storage convention, the schedule ends at the literal
target graph as well as matching all its marked edges. -/
theorem exact_sequence_between_loyal_equivalents {base : Diagram V}
    (finite : Enumerated V) (first : LoyalEquivalent base g) (second : LoyalEquivalent base h)
    (balance : InvariantHeadBalance g) (sameStorage : g.bidirected = h.bidirected) :
    CoveredReversalSequence g h := by
  obtain ⟨endpoint, marked, steps⟩ := sequence_between_loyal_equivalents finite first second balance
  have equal : endpoint = h :=
    same_marks_eq_of_stored_spouses marked (steps.bidirected_eq.symm.trans sameStorage)
  exact equal ▸ steps


/-- Head balance is a property of the equivalence class. -/
theorem invariant_head_balance_at_equivalent (mag : BaseMAG g) (target : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (balance : InvariantHeadBalance g) :
    InvariantHeadBalance h := by
  have heads (x y : V) : LoyalMAGCompletion.InvariantHead g x y ↔
      LoyalMAGCompletion.InvariantHead h x y :=
    ⟨fun fixed other otherMAG same => fixed other otherMAG (MarkovEquivalent.trans equivalent same),
      fun fixed other otherMAG same => fixed other otherMAG
        (MarkovEquivalent.trans (MarkovEquivalent.symm equivalent) same)⟩
  have tails (x y : V) : InvariantTail g x y ↔ InvariantTail h x y :=
    ⟨fun fixed other otherMAG same => fixed other otherMAG (MarkovEquivalent.trans equivalent same),
      fun fixed other otherMAG same => fixed other otherMAG
        (MarkovEquivalent.trans (MarkovEquivalent.symm equivalent) same)⟩
  intro x y z xy yz xz intoY circle adjacent
  exact (heads x z).mp (balance x y z xy yz xz ((heads x y).mpr intoY)
    ⟨fun head => circle.1 ((heads z y).mp head), fun tail => circle.2 ((tails y z).mp tail)⟩
    ((equivalent_same_skeleton mag target equivalent y z).mpr adjacent))

/-- The semantic spouse relation determines raw storage when it is symmetric. -/
theorem exact_sequence_between_symmetric_invariant_spouse_mags
    (finite : Enumerated V) (mag : BaseMAG g) (target : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (balance : InvariantHeadBalance g)
    (first : InvariantSpouses g) (second : InvariantSpouses h)
    (gSymmetric : ∀ ⦃x y⦄, g.bidirected x y → g.bidirected y x)
    (hSymmetric : ∀ ⦃x y⦄, h.bidirected x y → h.bidirected y x) : CoveredReversalSequence g h := by
  have same (x y : V) : Spouses g x y ↔ Spouses h x y :=
    ⟨fun present => first x y present h target equivalent,
      fun present => second x y present g mag (MarkovEquivalent.symm equivalent)⟩
  have storage : g.bidirected = h.bidirected := by
    funext x y
    apply propext
    exact ⟨fun present => ((same x y).mp (.inl present)).elim id (fun edge => hSymmetric edge),
      fun present => ((same x y).mpr (.inl present)).elim id (fun edge => gSymmetric edge)⟩
  obtain ⟨endpoint, marked, steps⟩ := sequence_between_invariant_spouse_mags finite mag target equivalent
    balance first same
  have equal : endpoint = h :=
    same_marks_eq_of_stored_spouses marked (steps.bidirected_eq.symm.trans storage)
  exact equal ▸ steps

theorem exact_sequence_between_symmetric_loyal_equivalents {base : Diagram V}
    (finite : Enumerated V) (first : LoyalEquivalent base g) (second : LoyalEquivalent base h)
    (balance : InvariantHeadBalance g)
    (gSymmetric : ∀ ⦃x y⦄, g.bidirected x y → g.bidirected y x)
    (hSymmetric : ∀ ⦃x y⦄, h.bidirected x y → h.bidirected y x) : CoveredReversalSequence g h :=
  exact_sequence_between_symmetric_invariant_spouse_mags finite first.mag second.mag
    (MarkovEquivalent.trans (MarkovEquivalent.symm first.equivalent) second.equivalent) balance
    (loyal_invariant_spouses first) (loyal_invariant_spouses second) gSymmetric hSymmetric

#print axioms sequence_between_invariant_spouse_mags
#print axioms sequence_between_loyal_equivalents
#print axioms exact_sequence_between_loyal_equivalents
#print axioms exact_sequence_between_symmetric_invariant_spouse_mags
#print axioms exact_sequence_between_symmetric_loyal_equivalents

end
end CtfLean.LEGReversalSchedule
