import Mathlib.Data.Finset.Lattice.Fold
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutGeometry
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantUnshieldedColliders
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.VerifiedLoyalMAGExistence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixPc

/-!
# Covering every compatible diagram by a CUT completion

A loyal MAG keeps all directed edges of the induced MAG and has only
invariant spouses. Inside each circle bucket its edges are directed,
and their reverse topological order is a perfect elimination order.
-/

namespace CtfLean.CutGeometry.Frame

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkSchedule
open LEGMarkEquivalence LEGRanking LoyalMAGCompletion InvariantUnshieldedColliders
open PAGRootedCompletion PAGRootedBucketOrientation PAGStandardAugmentation
open PAGParallelPrefixPc VerifiedLoyalMAGExistence CutTerms
open FiniteExogenous

variable {n : ℕ} {B : Type} {R : Diagram (Fin n)} {b : Fin n → B}
  {g : WorldTerms.Graph (Fin n)} {bi : Fin n → Fin n → Prop}

private theorem reverse_positions {D : Diagram (Fin n)} (valid : BaseMAG D) :
    ∃ pos : Fin n → ℕ, Function.Injective pos ∧ ∀ x y, D.directed x y → pos y < pos x := by
  have all : Enumerated (Fin n) := ⟨List.finRange n,by simp⟩
  obtain ⟨r,increases⟩ := finite_acyclic_has_ranking all D (fun {_ _} => valid.acyclic _ _)
  let rank := fun x : Fin n => r x * n + x.val
  have before (x y : Fin n) (lt : r x < r y) : rank x < rank y := by
    have mult := Nat.mul_le_mul_right n (show r x + 1 ≤ r y from lt)
    rw [Nat.add_mul,Nat.one_mul] at mult
    dsimp [rank]
    omega
  have inj : Function.Injective rank := by
    intro x y equal
    have same : r x = r y := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_lt (fun h => (Nat.ne_of_lt (before _ _ h)) equal.symm)
      · exact Nat.le_of_not_lt (fun h => (Nat.ne_of_lt (before _ _ h)) equal)
    apply Fin.ext
    dsimp [rank] at equal
    rw [same] at equal
    omega
  let top := Finset.univ.sup rank
  have bound (x : Fin n) : rank x ≤ top := Finset.le_sup (f := rank) (Finset.mem_univ x)
  refine ⟨fun x => top - rank x, ?_, ?_⟩
  · intro x y equal
    apply inj
    have hx := bound x
    have hy := bound y
    change top - rank x = top - rank y at equal
    omega
  · intro x y edge
    have later := before x y (increases edge)
    have hy := bound y
    change top - rank y < top - rank x
    omega

set_option maxHeartbeats 1100000 in
/-- A single standard completion covers all actual parent sets at once. -/
theorem cover (F : Frame R b) (mem : DiagramInClass R g bi) :
    ∃ d : F.Order, ∀ v, parents g v ⊆ F.H d v := by
  classical
  obtain ⟨mag,valid,equiv,compatible⟩ := mem
  obtain ⟨loyal,witness⟩ := finite_MAG_has_loyal_equivalent valid ⟨List.finRange n,by simp⟩
  have back := MarkovEquivalent.symm equiv
  have toLoyal := MarkovEquivalent.trans back witness.equivalent
  have skeleton := equivalent_same_skeleton F.valid witness.mag toLoyal
  obtain ⟨pos,inj,reverse⟩ := reverse_positions witness.mag
  have internal (x y : Fin n) (same : b x = b y) (possible : possibleParent R x y)
      (later : pos y < pos x) : loyal.directed x y := by
    rcases (skeleton x y).mp possible.1 with arrow | opposite | spouse
    · exact arrow
    · exact (Nat.lt_asymm later (reverse _ _ opposite)).elim
    · have invariant : InvariantHead R x y :=
        fun D good eq => .inr (witness.invariant x y spouse D good (MarkovEquivalent.trans equiv eq))
      exact (((F.marks x y possible.1).mp same).1 invariant).elim
  have chord (x y z : Fin n) (sx : b x = b z) (sy : b y = b z)
      (px : possibleParent R x z) (py : possibleParent R y z)
      (lx : pos z < pos x) (ly : pos z < pos y) (diff : x ≠ y) : possibleParent R x y := by
    have adjacent : GraphAdj R x y := by
      apply Classical.byContradiction
      intro missing
      have collider : UnshieldedCollider loyal x z y :=
        ⟨diff,fun pair => missing ((skeleton x y).mpr pair),
          .inl (internal x z sx px lx), .inl (internal y z sy py ly)⟩
      have fixed := (unshielded_collider_heads_invariant witness.mag collider).1
      have head : InvariantHead R x z :=
        fun D good eq => fixed D good (MarkovEquivalent.trans (MarkovEquivalent.symm toLoyal) eq)
      exact ((F.marks x z px.1).mp sx).1 head
    exact ⟨adjacent,((F.marks x y adjacent).mp (sx.trans sy.symm)).2⟩
  let top := Finset.univ.sup pos
  have bound (x : Fin n) : pos x < top + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := pos) (Finset.mem_univ x))
  let d : F.Order := ⟨pos,top+1,bound,fun _ _ _ eq => inj eq,
    fun _ _ impossible => impossible.elim,chord⟩
  refine ⟨d,?_⟩
  intro y x hx
  have edge : (⟨g.parent,bi⟩ : Diagram (Fin n)).directed x y := (parent_mem g).mp hx
  have different : x ≠ y := fun eq => compatible.acyclic edge (eq ▸ .refl x)
  have induced : mag.directed x y := (compatible.projects.directed x y).mp
    ⟨⟨false,true,[],.single different (.inl ⟨rfl,rfl,edge⟩)⟩,.tail (.refl x) edge⟩
  exact (parent_mem (F.graph d)).mpr
    ⟨actual_parent_is_possible F.valid valid back compatible edge,.inr (reverse x y (witness.loyal induced))⟩

#print axioms cover

end CtfLean.CutGeometry.Frame
