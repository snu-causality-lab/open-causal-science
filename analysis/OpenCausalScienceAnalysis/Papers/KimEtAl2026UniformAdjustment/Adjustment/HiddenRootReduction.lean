import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OrdinaryProjectionAdapter
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointCanonicalAdjustment

/-!
# Reduction to hidden roots

Appendix D.2.1 of arXiv:2612.33308v1 keeps one hidden root for each maximal
set of at least two observed vertices reached through hidden paths. Here the
reduced edge relation is on the original vertex type, with discarded vertices
isolated. The lemmas compare projections, forbidden sets and proper back-door
graphs, and bound the number of retained hidden roots.
-/

namespace NPAdjustment.HiddenRootReduction

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion NPAdjustment.RestrictedBackdoorProjection
open NPAdjustment.OrdinaryProjectionAdapter

variable {V : Type}

def reduced (e : Rel V) (obs keep : V → Prop) (x y : V) : Prop :=
  ProjDirected e obs x y ∨
    (¬ obs x ∧ keep x ∧ obs y ∧ HiddenTail e obs x y)

variable {e : Rel V} {obs keep : V → Prop}

theorem target_observed {x y : V} (edge : reduced e obs keep x y) : obs y := by
  rcases edge with directed | root
  · exact directed.2.1
  · exact root.2.2.1

theorem removed_hidden_isolated {x y : V} (hidden : ¬ obs x) (removed : ¬ keep x) :
    ¬ reduced e obs keep x y ∧ ¬ reduced e obs keep y x := by
  constructor
  · rintro (directed | root)
    · exact hidden directed.1
    · exact removed root.2.1
  · exact fun edge => hidden (target_observed edge)

private theorem tail_from_observed {x y : V} (seen : obs x)
    (tail : HiddenTail (reduced e obs keep) obs x y) : x = y := by
  cases tail with
  | here => rfl
  | prepend hidden _ _ => exact (hidden seen).elim

private theorem reduced_hidden_tail {x y : V} (hidden : ¬ obs x) (seen : obs y) :
    HiddenTail (reduced e obs keep) obs x y ↔ keep x ∧ HiddenTail e obs x y := by
  constructor
  · intro tail
    cases tail with
    | here => exact (hidden seen).elim
    | prepend _ edge rest =>
      cases tail_from_observed (target_observed edge) rest
      rcases edge with directed | root
      · exact (hidden directed.1).elim
      · exact ⟨root.2.1, root.2.2.2⟩
  · rintro ⟨kept, tail⟩
    exact .prepend hidden (.inr ⟨hidden, kept, seen, tail⟩) (.here _)

theorem projected_directed (x y : V) :
    ProjDirected (reduced e obs keep) obs x y ↔ ProjDirected e obs x y := by
  constructor
  · rintro ⟨seen, _, w, edge, tail⟩
    cases tail_from_observed (target_observed edge) tail
    exact edge.elim id (fun root => (root.1 seen).elim)
  · intro arrow
    exact ⟨arrow.1, arrow.2.1, y, .inl arrow, .here y⟩

/-- Each hidden vertex with two distinct observed hits is represented by a kept
hidden vertex that reaches all of its observed hits. -/
def Dominates (e : Rel V) (obs keep : V → Prop) : Prop :=
  ∀ u, ¬ obs u →
    (∃ x y, obs x ∧ obs y ∧ x ≠ y ∧ HiddenTail e obs u x ∧ HiddenTail e obs u y) →
    ∃ v, ¬ obs v ∧ keep v ∧
      ∀ w, obs w → HiddenTail e obs u w → HiddenTail e obs v w

theorem projected_bidirected (dominates : Dominates e obs keep) (x y : V) :
    ProjBidirected (reduced e obs keep) obs x y ↔ ProjBidirected e obs x y := by
  constructor
  · rintro ⟨hx, hy, distinct, u, hu, left, right⟩
    exact ⟨hx, hy, distinct, u, hu, ((reduced_hidden_tail hu hx).mp left).2,
      ((reduced_hidden_tail hu hy).mp right).2⟩
  · rintro ⟨hx, hy, distinct, u, hu, left, right⟩
    obtain ⟨v, hv, kept, carries⟩ := dominates u hu ⟨x, y, hx, hy, distinct, left, right⟩
    exact ⟨hx, hy, distinct, v, hv, (reduced_hidden_tail hv hx).mpr ⟨kept, carries x hx left⟩,
      (reduced_hidden_tail hv hy).mpr ⟨kept, carries y hy right⟩⟩

theorem projection_eq (dominates : Dominates e obs keep) :
    projection (reduced e obs keep) obs = projection e obs := by
  have directed : ProjDirected (reduced e obs keep) obs = ProjDirected e obs :=
    funext fun x => funext fun y => propext (projected_directed x y)
  have bidirected : ProjBidirected (reduced e obs keep) obs = ProjBidirected e obs :=
    funext fun x => funext fun y => propext (projected_bidirected dominates x y)
  unfold projection
  rw [directed, bidirected]

theorem root_count [Fintype {x : V // ¬ obs x ∧ keep x}] [Fintype {x : V // ¬ obs x}] :
    Fintype.card {x : V // ¬ obs x ∧ keep x} ≤ Fintype.card {x : V // ¬ obs x} :=
  Fintype.card_le_of_injective (fun x => ⟨x.val, x.property.1⟩)
    (fun _ _ eq => Subtype.ext (congrArg (fun z : {x : V // ¬ obs x} => z.val) eq))

theorem observed_edge {x y : V} (seen : obs x) :
    reduced e obs keep x y ↔ ProjDirected e obs x y :=
  ⟨fun edge => edge.elim id (fun root => (root.1 seen).elim), Or.inl⟩

private theorem map_ancestor_from_observed {f g : Rel V}
    (stays : ∀ {x y}, f x y → obs y)
    (transfer : ∀ {x y}, obs x → f x y → g x y)
    {x y : V} (seen : obs x) (path : Ancestor f x y) : obs y ∧ Ancestor g x y := by
  induction path with
  | refl => exact ⟨seen, .refl _⟩
  | tail _ edge ih => exact ⟨stays edge, .tail ih.2 (transfer ih.1 edge)⟩

private theorem observed_untreated {sources : V → Prop} {x y : V} (seen : obs x) :
    JointGraph.UntreatedPath (reduced e obs keep) sources x y ↔
    JointGraph.UntreatedPath (ProjDirected e obs) sources x y := by
  constructor
  · intro path
    exact (map_ancestor_from_observed
      (f := fun x y => reduced e obs keep x y ∧ ¬ sources x ∧ ¬ sources y)
      (g := fun x y => ProjDirected e obs x y ∧ ¬ sources x ∧ ¬ sources y)
      (fun {_ _} h => target_observed h.1)
      (fun {_ _} hx h => ⟨(observed_edge hx).mp h.1, h.2⟩) seen path).2
  · intro path
    exact (map_ancestor_from_observed
      (f := fun x y => ProjDirected e obs x y ∧ ¬ sources x ∧ ¬ sources y)
      (g := fun x y => reduced e obs keep x y ∧ ¬ sources x ∧ ¬ sources y)
      (fun {_ _} h => h.1.2.1)
      (fun {_ _} _ h => ⟨.inl h.1, h.2⟩) seen path).2

theorem forbidden_eq (sources : V → Prop) (target : V)
    (observed_sources : ∀ x, sources x → obs x) :
    JointGraph.Forbidden (reduced e obs keep) sources target =
    JointGraph.Forbidden (ProjDirected e obs) sources target := by
  funext v
  apply propext
  constructor
  · rintro (source | ⟨w, ⟨nw, a, h, ha, ah, nh, hw, wy⟩, reaches⟩)
    · exact .inl source
    · have seenH := target_observed ah
      have seenW := (map_ancestor_from_observed (f := fun x y => reduced e obs keep x y ∧ ¬ sources x ∧ ¬ sources y)
        (g := reduced e obs keep)
        (fun {_ _} edge => target_observed edge.1) (fun {_ _} _ edge => edge.1) seenH hw).1
      exact .inr ⟨w, ⟨nw, a, h, ha, (observed_edge (observed_sources a ha)).mp ah, nh,
        (observed_untreated seenH).mp hw, (observed_untreated seenW).mp wy⟩,
        (map_ancestor_from_observed (f := reduced e obs keep) (g := ProjDirected e obs)
          target_observed (fun {_ _} seen edge => (observed_edge seen).mp edge)
          seenW reaches).2⟩
  · rintro (source | ⟨w, ⟨nw, a, h, ha, ah, nh, hw, wy⟩, reaches⟩)
    · exact .inl source
    · have seenW := (map_ancestor_from_observed (f := fun x y => ProjDirected e obs x y ∧ ¬ sources x ∧ ¬ sources y)
        (g := ProjDirected e obs)
        (fun {_ _} edge => edge.1.2.1) (fun {_ _} _ edge => edge.1) ah.2.1 hw).1
      exact .inr ⟨w, ⟨nw, a, h, ha, .inl ah, nh, (observed_untreated ah.2.1).mpr hw,
        (observed_untreated seenW).mpr wy⟩,
        (map_ancestor_from_observed (f := ProjDirected e obs) (g := reduced e obs keep)
          (fun {_ _} edge => edge.2.1) (fun {_ _} _ edge => Or.inl edge)
          seenW reaches).2⟩

private theorem observed_backdoor_edge {sources : V → Prop} {target x y : V} (seen : obs x) :
    JointGraph.Backdoor (reduced e obs keep) sources target x y ↔
      JointGraph.Backdoor (ProjDirected e obs) sources target x y := by
  constructor
  · rintro ⟨edge, retained⟩
    exact ⟨(observed_edge seen).mp edge, fun h =>
      retained ⟨h.1, h.2.1, (observed_untreated (target_observed edge)).mpr h.2.2⟩⟩
  · rintro ⟨edge, retained⟩
    exact ⟨.inl edge, fun h => retained ⟨h.1, h.2.1, (observed_untreated edge.2.1).mp h.2.2⟩⟩

private theorem backdoor_hidden_tail {sources : V → Prop} {target x y : V}
    (observed_sources : ∀ u, sources u → obs u) :
    HiddenTail (JointGraph.Backdoor (reduced e obs keep) sources target) obs x y ↔
    HiddenTail (reduced e obs keep) obs x y := by
  constructor <;> intro path <;> induction path with
  | here => exact .here _
  | prepend hidden edge _ ih =>
    first
    | exact .prepend hidden edge.1 ih
    | exact .prepend hidden ⟨edge, fun removed => hidden (observed_sources _ removed.1)⟩ ih

theorem backdoor_projection_eq (dominates : Dominates e obs keep)
    (sources : V → Prop) (target : V) (observed_sources : ∀ u, sources u → obs u) :
    projection (JointGraph.Backdoor (reduced e obs keep) sources target) obs =
      JointCanonicalAdjustment.properBackdoor (projection e obs) sources target := by
  have directed :
      ProjDirected (JointGraph.Backdoor (reduced e obs keep) sources target) obs =
        JointGraph.Backdoor (ProjDirected e obs) sources target := by
    funext x y
    apply propext
    constructor
    · rintro ⟨hx, _, z, edge, tail⟩
      have same := tail_from_observed (target_observed edge.1)
        ((backdoor_hidden_tail observed_sources).mp tail)
      cases same
      exact (observed_backdoor_edge hx).mp edge
    · intro edge
      exact ⟨edge.1.1, edge.1.2.1, y, (observed_backdoor_edge edge.1.1).mpr edge, .here _⟩
  have bidirected :
      ProjBidirected (JointGraph.Backdoor (reduced e obs keep) sources target) obs =
        ProjBidirected e obs := by
    funext x y
    apply propext
    refine Iff.trans ?_ (projected_bidirected dominates x y)
    constructor
    · rintro ⟨hx, hy, ne, u, hu, left, right⟩
      exact ⟨hx, hy, ne, u, hu, (backdoor_hidden_tail observed_sources).mp left,
        (backdoor_hidden_tail observed_sources).mp right⟩
    · rintro ⟨hx, hy, ne, u, hu, left, right⟩
      exact ⟨hx, hy, ne, u, hu, (backdoor_hidden_tail observed_sources).mpr left,
        (backdoor_hidden_tail observed_sources).mpr right⟩
  unfold projection JointCanonicalAdjustment.properBackdoor
  rw [directed, bidirected]

#print axioms forbidden_eq
#print axioms backdoor_projection_eq

section FiniteSelection

variable [Fintype V]

open Classical in
noncomputable def firstHits (e : Rel V) (obs : V → Prop) (u : V) : Finset V :=
  Finset.univ.filter (fun x => obs x ∧ HiddenTail e obs u x)

private theorem mem_firstHits {u x : V} :
    x ∈ firstHits e obs u ↔ obs x ∧ HiddenTail e obs u x := by
  simp [firstHits]

noncomputable def chosenRoot (hits : Finset V)
    (existsHidden : ∃ u, ¬ obs u ∧ firstHits e obs u = hits) : V :=
  Classical.choose existsHidden

/-- Keep one original hidden vertex per distinct maximal first-hit set of size at least two. -/
def maximalRoots (e : Rel V) (obs : V → Prop) (v : V) : Prop :=
  ∃ (hits : Finset V) (witness : ∃ u, ¬ obs u ∧ firstHits e obs u = hits),
    2 ≤ hits.card ∧
      (∀ w, ¬ obs w → hits ⊆ firstHits e obs w → firstHits e obs w = hits) ∧
      v = chosenRoot hits witness

theorem maximalRoots_dominate : Dominates e obs (maximalRoots e obs) := by
  classical
  intro u hidden ⟨x, y, hx, hy, distinct, tailX, tailY⟩
  let candidates := Finset.univ.filter
    (fun v : V => ¬ obs v ∧ firstHits e obs u ⊆ firstHits e obs v)
  have memU : u ∈ candidates := by simp [candidates, hidden]
  obtain ⟨v, memV, maxV⟩ :=
    Finset.exists_max_image candidates (fun w => (firstHits e obs w).card) ⟨u, memU⟩
  obtain ⟨vHidden, covers⟩ := (Finset.mem_filter.mp memV).2
  let hits := firstHits e obs v
  have witness : ∃ w, ¬ obs w ∧ firstHits e obs w = hits := ⟨v, vHidden, rfl⟩
  have maximal : ∀ w, ¬ obs w → hits ⊆ firstHits e obs w → firstHits e obs w = hits := by
    intro w wHidden contains
    have memW : w ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, wHidden,
      fun _ hx => contains (covers hx)⟩
    exact (Finset.eq_of_subset_of_card_le contains (maxV w memW)).symm
  have pair : ({x, y} : Finset V) ⊆ hits := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact covers (mem_firstHits.mpr ⟨hx, tailX⟩)
    · exact covers (mem_firstHits.mpr ⟨hy, tailY⟩)
  have size : 2 ≤ hits.card := by
    simpa [distinct] using Finset.card_le_card pair
  obtain ⟨hiddenRoot, rootHits⟩ := Classical.choose_spec witness
  refine ⟨chosenRoot hits witness, hiddenRoot, ⟨hits, witness, size, maximal, rfl⟩, ?_⟩
  intro w hw reaches
  have memW : w ∈ hits := covers (mem_firstHits.mpr ⟨hw, reaches⟩)
  change firstHits e obs (chosenRoot hits witness) = hits at rootHits
  rw [← rootHits] at memW
  exact (mem_firstHits.mp memW).2

theorem maximal_root_projection :
    projection (reduced e obs (maximalRoots e obs)) obs = projection e obs :=
  projection_eq maximalRoots_dominate

end FiniteSelection

#print axioms maximalRoots_dominate
#print axioms maximal_root_projection
#print axioms projection_eq
#print axioms root_count
#print axioms removed_hidden_isolated

end NPAdjustment.HiddenRootReduction
