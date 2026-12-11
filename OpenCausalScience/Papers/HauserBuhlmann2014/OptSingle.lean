module
public import OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2

/-! Equation (1), Lemma 2, and the minimax step of Proposition 4 in
Hauser and Bühlmann (2014), pp. 928, 930–931 and 937–938.

<https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf>
-/

namespace OpenCausalScience.Papers.HauserBuhlmann2014.OptSingle

open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph (Equivalent)
open Corollary2 (Line equivalent_iff_signature_and_cut_skeletons)
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Papers.VermaPearl1990.Equivalence
open OpenCausalScience.Papers.Chickering1995.Transformation (SameSignature)

@[expose] public section

variable {n : Nat}

/-- A perfect intervention on one vertex. -/
def singletonTarget (v : Fin n) : Target n := fun u => u == v

private theorem boolean_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem parent_column_determines_outgoing {G H : DAG n} {u v : Fin n}
    (same : SameSkeleton G H) (parent : G.edge v u = H.edge v u)
    (arrow : G.edge u v = true) : H.edge u v = true := by
  rcases (same u v).mp (.inl arrow) with forward | reverse
  · exact forward
  · exact (G.no_directed_cycle u (.extend (.single arrow) (parent.trans reverse))).elim

/-- The cut skeleton for a singleton is determined by its incoming neighbors,
given the observational skeleton. The converse says that the cut reveals those neighbors. -/
theorem singleton_cut_skeleton_iff_parents {G H : DAG n} (same : SameSkeleton G H) (target : Fin n) :
    SameSkeleton (cutIncoming G (singletonTarget target)) (cutIncoming H (singletonTarget target)) ↔
      ∀ u, G.edge u target = H.edge u target := by
  rw [cut_skeleton_iff_crossing_directions _ same]
  constructor
  · intro crossing u
    by_cases self : u = target
    · subst u
      exact boolean_eq_of_true_iff ⟨fun arrow => (G.no_directed_cycle target (.single arrow)).elim,
        fun arrow => (H.no_directed_cycle target (.single arrow)).elim⟩
    · apply boolean_eq_of_true_iff
      exact crossing u target (by simp [singletonTarget, self])
  · intro parents u v crossing
    by_cases ut : u = target
    · subst u
      exact ⟨parent_column_determines_outgoing same (parents v),
        parent_column_determines_outgoing (fun x y => (same x y).symm) (parents v).symm⟩
    · by_cases vt : v = target
      · subst v
        rw [parents u]
      · exact (crossing ((beq_false_of_ne ut).trans (beq_false_of_ne vt).symm)).elim

/-- The observational signature and one incoming-neighbor record determine the
singleton interventional signature. -/
theorem singleton_signature_iff_parents {G H : DAG n} (same : SameSignature G H) (target : Fin n) :
    signaturesMatch (cutIncoming G (singletonTarget target))
      (cutIncoming H (singletonTarget target)) = true ↔
      ∀ u, G.edge u target = H.edge u target := by
  rw [← singleton_cut_skeleton_iff_parents same.1 target]
  exact ⟨fun compatible => ((signaturesMatch_iff _ _).mp compatible).1,
    fun skeleton => signaturesMatch_iff_same_dConnections.mpr
      (same_dConnections_after_cut _ same skeleton)⟩

/-- Lemma 2 at the signature level. An old-class match and equality of the
target's incoming-neighbor record give a match after adding the singleton. -/
theorem append_singleton_match_of_parents {G H : DAG n} {regimes : List (Target n)}
    (conservative : Conservative regimes) (old : cutSignaturesMatch regimes G H = true)
    (target : Fin n) (parents : ∀ u, G.edge u target = H.edge u target) :
    cutSignaturesMatch (regimes ++ [singletonTarget target]) G H = true := by
  have signature : SameSignature G H :=
    ((cut_signatures_iff_observational_and_cut_skeletons conservative).mp
      fun regime member => (signaturesMatch_iff _ _).mp
        (List.all_eq_true.mp old regime member)).1
  apply List.all_eq_true.mpr
  intro regime member
  rcases List.mem_append.mp member with oldRegime | newRegime
  · exact List.all_eq_true.mp old regime oldRegime
  · have equal := List.mem_singleton.mp newRegime
    subst regime
    exact (singleton_signature_iff_parents signature target).mpr parents

/-- Lemma 2 for two DAGs of the same conservative intervention class:
the recorded parent decisions only have to agree on the target's undirected
neighbors in the old essential graph. -/
theorem equivalent_append_singleton_of_line_parents {D G H : DAG n} {regimes : List (Target n)}
    (conservative : Conservative regimes) (first : Equivalent regimes D G)
    (second : Equivalent regimes D H) (target : Fin n)
    (agrees : ∀ u, Line regimes D u target → G.edge u target = H.edge u target) :
    Equivalent (regimes ++ [singletonTarget target]) G H := by
  have equivalent : Equivalent regimes G H :=
    fun t h c x y => (first t h c x y).symm.trans (second t h c x y)
  have skeleton := ((equivalent_iff_signature_and_cut_skeletons conservative).mp equivalent).1.1
  have incoming (u : Fin n) : G.edge u target = H.edge u target := by
    apply boolean_eq_of_true_iff
    constructor
    · intro arrow
      rcases (skeleton u target).mp (.inl arrow) with same | reversed
      · exact same
      · exact (agrees u ⟨⟨G, first, arrow⟩, ⟨H, second, reversed⟩⟩).symm.trans arrow
    · intro arrow
      rcases (skeleton u target).mpr (.inl arrow) with same | reversed
      · exact same
      · exact (agrees u ⟨⟨H, second, arrow⟩, ⟨G, first, reversed⟩⟩).trans arrow
  apply (cutSignaturesMatch_iff _ _ _).mp
  exact append_singleton_match_of_parents conservative
    ((cutSignaturesMatch_iff _ _ _).mpr equivalent) target incoming

/-- The worst remaining-line count over a finite collection of cases. -/
def worst {α : Type} (score : α → Nat) (cases : List α) : Nat :=
  (cases.map score).foldr max 0

private theorem le_worst {α : Type} {score : α → Nat} {cases : List α} {a : α}
    (member : a ∈ cases) : score a ≤ worst score cases := by
  induction cases with
  | nil => simp at member
  | cons b rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

private theorem worst_le {α : Type} {score : α → Nat} {cases : List α} {bound : Nat}
    (bounded : ∀ a ∈ cases, score a ≤ bound) : worst score cases ≤ bound := by
  induction cases with
  | nil => exact Nat.zero_le _
  | cons b rest ih =>
    exact Nat.max_le.mpr ⟨bounded b (List.mem_cons_self),
      ih fun a member => bounded a (List.mem_cons_of_mem _ member)⟩

/-- The max in Eq. (1) can be taken over any sublist containing a representative
of each outcome score. The published algorithm obtains representatives from
neighbor cliques and LexBFS. -/
theorem worst_eq_of_representatives {α : Type} (score : α → Nat) {reps cases : List α}
    (included : ∀ a ∈ reps, a ∈ cases)
    (represented : ∀ a ∈ cases, ∃ b ∈ reps, score a = score b) :
    worst score reps = worst score cases := by
  apply Nat.le_antisymm
  · exact worst_le fun a member => le_worst (included a member)
  · apply worst_le
    intro a member
    obtain ⟨b, inReps, same⟩ := represented a member
    rw [same]
    exact le_worst inReps

end
end OpenCausalScience.Papers.HauserBuhlmann2014.OptSingle
