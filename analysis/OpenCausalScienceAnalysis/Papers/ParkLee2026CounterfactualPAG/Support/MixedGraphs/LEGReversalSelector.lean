import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredMarkLegitimacy
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantUnshieldedColliders

/-! Covered-parent selection for the differing orientation chosen by
the minimum head and maximum tail rule. -/

namespace CtfLean.LEGReversalSelector

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence CoveredMarkLegitimacy InvariantUnshieldedColliders

variable {V : Type} {g h : Diagram V} {a b : V}

theorem flips_of_difference (mag : BaseMAG g) (target : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (spouses : ∀ x y, Spouses g x y ↔ Spouses h x y)
    (difference : Difference g h a b) : h.directed b a := by
  rcases (equivalent_same_skeleton mag target equivalent a b).mp (.inl difference.1) with
    same | reversed | paired
  · exact (difference.2 same).elim
  · exact reversed
  · exact ((mag.ancestral a b ((spouses a b).mpr paired)).1 (.tail (.refl a) difference.1)).elim

private theorem arrow_tail_blocks_head (mag : BaseMAG g) (arrow : g.directed a b) :
    ¬ HeadInto g b a := by
  rintro (reversed | paired)
  · exact mag.acyclic a b arrow (.tail (.refl b) reversed)
  · exact (mag.ancestral b a paired).2 (.tail (.refl a) arrow)

theorem selected_reversal_covered (mag : BaseMAG g) (target : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (spouses : ∀ x y, Spouses g x y ↔ Spouses h x y)
    {rank : V → Nat} (ranked : Ranking g rank) (selected : Selected g h rank a b)
    (sameNeighbors : ∀ x, Spouses g a x ↔ Spouses g b x) :
    CoveredDirectedEdge g a b := by
  have forward := selected.differs.1
  have reverse := flips_of_difference mag target equivalent spouses selected.differs
  have earlier {x y : V} (present : g.directed x y) (before : rank y < rank b) :
      h.directed x y :=
    Classical.byContradiction (fun missing =>
      (Nat.not_lt_of_ge (selected.minHead x y ⟨present, missing⟩)) before)
  have parentForward {p : V} (pa : g.directed p a) : g.directed p b := by
    have path := Ancestor.tail (.tail (.refl p) pa) forward
    have distinct : p ≠ b := by
      intro same
      subst p
      exact mag.acyclic b a pa (.tail (.refl a) forward)
    have inTarget := earlier pa (ranked forward)
    have adjacent : GraphAdj g p b := by
      apply Classical.byContradiction
      intro absent
      have collider : UnshieldedCollider h p a b :=
        ⟨distinct, fun present => absent ((equivalent_same_skeleton mag target equivalent p b).mpr present),
          .inl inTarget, .inl reverse⟩
      have transferred := equivalent_MAG_preserves_unshielded target mag
        (MarkovEquivalent.symm equivalent) collider
      exact arrow_tail_blocks_head mag forward transferred.2.2.2
    rcases adjacent with direct | back | pair
    · exact direct
    · exact (mag.acyclic b p back path).elim
    · exact ((mag.ancestral p b pair).1 path).elim
  have parentBack {p : V} (pb : g.directed p b) (notTail : p ≠ a) : g.directed p a := by
    have adjacent : GraphAdj g p a := by
      apply Classical.byContradiction
      intro absent
      have collider : UnshieldedCollider g p b a :=
        ⟨notTail, absent, .inl pb, .inl forward⟩
      have transferred := equivalent_MAG_preserves_unshielded mag target equivalent collider
      exact arrow_tail_blocks_head target reverse transferred.2.2.2
    rcases adjacent with direct | ap | pair
    · exact direct
    · have remainsPB : h.directed p b := Classical.byContradiction (fun missing =>
        (Nat.not_lt_of_ge (selected.maxTail p ⟨pb, missing⟩)) (ranked ap))
      have remainsAP := earlier ap (ranked pb)
      exact (target.acyclic b a reverse (.tail (.tail (.refl a) remainsAP) remainsPB)).elim
    · have bp := (sameNeighbors p).mp (pair.elim Or.inr Or.inl)
      exact ((mag.ancestral b p bp).2 (.tail (.refl p) pb)).elim
  refine ⟨forward, fun p => ⟨?_, ?_⟩, sameNeighbors⟩
  · intro parent
    by_cases equal : p = a
    · exact .inr equal
    · exact .inl (parentBack parent equal)
  · rintro (parent | rfl)
    · exact parentForward parent
    · exact forward

#print axioms flips_of_difference
#print axioms selected_reversal_covered

end CtfLean.LEGReversalSelector
