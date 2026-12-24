import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalCirclePaths

/-! Reversible directed edges in a graph with only invariant spouses
have equal spouse sets, given the usual invariant-head balance property. -/

namespace CtfLean.LEGReversalSpouses

open BowDownward LatentProjection MSeparation LEGMarkSchedule LEGMarkSelection
open LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance LoyalCirclePaths

variable {V : Type} {base g h : Diagram V}

def InvariantSpouses (g : Diagram V) : Prop :=
  ∀ x y, Spouses g x y → ∀ other, BaseMAG other →
    MarkovEquivalent g other → Spouses other x y

theorem InvariantSpouses.transfer (invariant : InvariantSpouses g) (equivalent : MarkovEquivalent g h)
    (sameSpouses : ∀ x y, Spouses g x y ↔ Spouses h x y) : InvariantSpouses h :=
  fun x y spouse other mag same => invariant x y ((sameSpouses x y).mpr spouse) other mag
    (MarkovEquivalent.trans equivalent same)

theorem loyal_invariant_spouses (witness : LoyalEquivalent base g) : InvariantSpouses g :=
  fun x y spouse other mag same =>
    witness.invariant x y spouse other mag (MarkovEquivalent.trans witness.equivalent same)

private theorem arrow_excludes_opposite_head (mag : BaseMAG g) {x y : V} (arrow : g.directed x y) :
    ¬ HeadInto g y x := by
  rintro (reverse | pair)
  · exact mag.acyclic x y arrow (.tail (.refl y) reverse)
  · exact (mag.ancestral y x pair).2 (.tail (.refl x) arrow)

private theorem heads_force_spouses (mag : BaseMAG g) {x y : V}
    (forward : HeadInto g x y) (backward : HeadInto g y x) : Spouses g x y := by
  rcases forward with directed | pair
  · exact (arrow_excludes_opposite_head mag directed backward).elim
  · exact pair

theorem reversible_edge_equal_spouses
    (baseMAG : BaseMAG base) (balance : InvariantHeadBalance base)
    (mag : BaseMAG g) (target : BaseMAG h) (currentClass : MarkovEquivalent base g)
    (targetClass : MarkovEquivalent base h) (invariant : InvariantSpouses g)
    {a b : V} (forward : g.directed a b) (backward : h.directed b a) :
    ∀ x, Spouses g a x ↔ Spouses g b x := by
  have distinct : a ≠ b := by
    intro equal
    subst b
    exact mag.acyclic a a forward (.refl a)
  have circles : CirclePair base a b :=
    ⟨fun fixed => arrow_excludes_opposite_head target backward (fixed h target targetClass),
     fun fixed => arrow_excludes_opposite_head mag forward (fixed g mag currentClass)⟩
  have relay {u v x : V} (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v)
      (edge : GraphAdj g u v) (marks : CirclePair base u v) (spouse : Spouses g u x) :
      Spouses g v x := by
    have all (other : Diagram V) (otherMAG : BaseMAG other)
        (same : MarkovEquivalent base other) : Spouses other u x :=
      invariant u x spouse other otherMAG (MarkovEquivalent.trans (MarkovEquivalent.symm currentClass) same)
    have towardU : InvariantHead base x u := fun other otherMAG same =>
      .inr ((all other otherMAG same).elim Or.inr Or.inl)
    have towardX : InvariantHead base u x := fun other otherMAG same =>
      .inr (all other otherMAG same)
    have adjacent := (equivalent_same_skeleton baseMAG mag currentClass u v).mpr edge
    obtain ⟨headAtV, headAtX⟩ :=
      invariant_spouse_propagates_across_circle baseMAG balance xu uv xv towardU towardX marks adjacent
    exact heads_force_spouses mag (headAtX g mag currentClass) (headAtV g mag currentClass)
  intro x
  constructor
  · intro nearA
    have xa : x ≠ a := by
      intro equal
      subst x
      exact (mag.ancestral a a nearA).1 (.refl a)
    have xb : x ≠ b := by
      intro equal
      subst x
      exact (mag.ancestral a b nearA).1 (.tail (.refl a) forward)
    exact relay distinct xa xb (.inl forward) circles nearA
  · intro nearB
    have xb : x ≠ b := by
      intro equal
      subst x
      exact (mag.ancestral b b nearB).1 (.refl b)
    have xa : x ≠ a := by
      intro equal
      subst x
      exact (mag.ancestral b a nearB).2 (.tail (.refl a) forward)
    exact relay distinct.symm xb xa (.inr (.inl forward)) ⟨circles.2, circles.1⟩ nearB

#print axioms loyal_invariant_spouses
#print axioms reversible_edge_equal_spouses

end CtfLean.LEGReversalSpouses
