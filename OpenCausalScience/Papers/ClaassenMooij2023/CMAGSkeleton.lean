module
public import OpenCausalScience.Papers.MokhtarianEtAl2023.CyclicExperimentDesign

/-! # CMAG skeleton and endpoint marks

Algorithm 1 emits an undirected edge within the group consisting of a
vertex and its same-component parents. Each remaining parent has an
arrow into this group. Lemma 3 identifies the resulting skeleton with
ordinary and virtual adjacency.

Source: https://arxiv.org/pdf/2309.03092v1#page=7
-/

namespace OpenCausalScience.Papers.ClaassenMooij2023.CMAGSkeleton

open MokhtarianEtAl2023.CyclicExperimentDesign (DirectedReach)

@[expose] public section

variable {V : Type u}

def Adjacent (edge : V → V → Prop) (a b : V) : Prop :=
  edge a b ∨ edge b a

def VirtuallyAdjacent (edge : V → V → Prop) (a b : V) : Prop :=
  ¬ Adjacent edge a b ∧
    ∃ c, edge a c ∧ edge b c ∧ (DirectedReach edge c a ∨ DirectedReach edge c b)

def SameComponent (edge : V → V → Prop) (a b : V) : Prop :=
  DirectedReach edge a b ∧ DirectedReach edge b a

def Group (edge : V → V → Prop) (center member : V) : Prop :=
  member = center ∨ (edge member center ∧ DirectedReach edge center member)

def EmittedArrow (edge : V → V → Prop) (a b : V) : Prop :=
  ∃ center, edge a center ∧ ¬ DirectedReach edge center a ∧ Group edge center b

def EmittedLine (edge : V → V → Prop) (a b : V) : Prop :=
  ∃ center, Group edge center a ∧ Group edge center b

def CMAGAdjacent (edge : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (EmittedArrow edge a b ∨ EmittedArrow edge b a ∨ EmittedLine edge a b)

private theorem group_same_component {edge : V → V → Prop} {center v : V}
    (member : Group edge center v) : SameComponent edge center v := by
  rcases member with eq | ⟨arrow, reaches⟩
  · subst v
    exact ⟨.refl center, .refl center⟩
  · exact ⟨reaches, .step arrow (.refl center)⟩

/-- Emitting an arrow verifies ancestry in only its forward direction. -/
theorem emitted_arrow_ancestry {edge : V → V → Prop} {a b : V}
    (arrow : EmittedArrow edge a b) : DirectedReach edge a b ∧ ¬ DirectedReach edge b a := by
  obtain ⟨center, incoming, outside, member⟩ := arrow
  have component := group_same_component member
  exact ⟨.step incoming component.1, fun reverse => outside (component.1.trans reverse)⟩

/-- Emitting a line verifies both directed ancestries. -/
theorem emitted_line_ancestry {edge : V → V → Prop} {a b : V}
    (line : EmittedLine edge a b) : SameComponent edge a b := by
  obtain ⟨center, first, second⟩ := line
  have left := group_same_component first
  have right := group_same_component second
  exact ⟨left.2.trans right.1, right.2.trans left.1⟩

private theorem adjacent_or_virtual_of_parents {edge : V → V → Prop} {a b c : V}
    (ac : edge a c) (bc : edge b c)
    (back : DirectedReach edge c a ∨ DirectedReach edge c b) :
    Adjacent edge a b ∨ VirtuallyAdjacent edge a b := by
  classical
  by_cases adjacent : Adjacent edge a b
  · exact .inl adjacent
  · exact .inr ⟨adjacent, c, ac, bc, back⟩

/-- Lemma 3 for distinct vertices, with Algorithm 1's output defined
by its edge insertions. -/
theorem cmag_adjacent_iff_adjacent_or_virtual (edge : V → V → Prop) {a b : V}
    (distinct : a ≠ b) :
    CMAGAdjacent edge a b ↔ Adjacent edge a b ∨ VirtuallyAdjacent edge a b := by
  classical
  constructor
  · rintro ⟨_, forward | reverse | line⟩
    · obtain ⟨center, ac, _, same | ⟨bc, cb⟩⟩ := forward
      · subst b
        exact .inl (.inl ac)
      · exact adjacent_or_virtual_of_parents ac bc (.inr cb)
    · obtain ⟨center, bc, _, same | ⟨ac, ca⟩⟩ := reverse
      · subst a
        exact .inl (.inr bc)
      · exact adjacent_or_virtual_of_parents ac bc (.inl ca)
    · obtain ⟨center, same | ⟨ac, ca⟩, bb⟩ := line
      · subst a
        rcases bb with eq | ⟨bc, _⟩
        · exact False.elim (distinct eq.symm)
        · exact .inl (.inr bc)
      · rcases bb with same | ⟨bc, _⟩
        · subst b
          exact .inl (.inl ac)
        · exact adjacent_or_virtual_of_parents ac bc (.inl ca)
  · intro g
    refine ⟨distinct, ?_⟩
    rcases g with (ab | ba) | ⟨_, c, ac, bc, ca | cb⟩
    · by_cases back : DirectedReach edge b a
      · exact .inr (.inr ⟨b, .inr ⟨ab, back⟩, .inl rfl⟩)
      · exact .inl ⟨b, ab, back, .inl rfl⟩
    · by_cases back : DirectedReach edge a b
      · exact .inr (.inr ⟨a, .inl rfl, .inr ⟨ba, back⟩⟩)
      · exact .inr (.inl ⟨a, ba, back, .inl rfl⟩)
    · by_cases back : DirectedReach edge c b
      · exact .inr (.inr ⟨c, .inr ⟨ac, ca⟩, .inr ⟨bc, back⟩⟩)
      · exact .inr (.inl ⟨c, bc, back, .inr ⟨ac, ca⟩⟩)
    · by_cases back : DirectedReach edge c a
      · exact .inr (.inr ⟨c, .inr ⟨ac, back⟩, .inr ⟨bc, cb⟩⟩)
      · exact .inl ⟨c, ac, back, .inr ⟨bc, cb⟩⟩

end

end OpenCausalScience.Papers.ClaassenMooij2023.CMAGSkeleton
