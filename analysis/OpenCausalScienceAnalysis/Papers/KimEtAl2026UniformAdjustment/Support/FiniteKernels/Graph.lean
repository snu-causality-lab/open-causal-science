import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Nat.Find

/-! Directed reachability, ancestral moral separation, and the stage graphs
of Section 2.1. Relations are independent of any graph encoding. -/
namespace SequentialAdjustment.Graphical

open Relation

abbrev Arrow (V : Type*) := V → V → Prop
abbrev Reach {V : Type*} (G : Arrow V) := ReflTransGen G
abbrev Directed {V : Type*} (G : Arrow V) := TransGen G

variable {V : Type*}

def Ancestral (G : Arrow V) (K : Set V) : Prop :=
  ∀ ⦃u v⦄, G u v → v ∈ K → u ∈ K

theorem Ancestral.of_reach {G : Arrow V} {K : Set V} (hK : Ancestral G K)
    {u v : V} (h : Reach G u v) (hv : v ∈ K) : u ∈ K := by
  induction h with
  | refl => exact hv
  | tail _ edge ih => exact ih (hK edge hv)

def ancestorRegion (G : Arrow V) (D : Set V) : Set V :=
  {x | ∃ y ∈ D, Reach G x y}

def moralEdge (G : Arrow V) (D : Set V) (x y : V) : Prop :=
  x ∈ D ∧ y ∈ D ∧ (G x y ∨ G y x ∨ ∃ z ∈ D, G x z ∧ G y z)

def avoiding (E : Arrow V) (C : Set V) (x y : V) : Prop :=
  E x y ∧ x ∉ C ∧ y ∉ C

/-- d-separation in its ancestral moral graph formulation. -/
def DSeparated (G : Arrow V) (X Y C : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ Reach (avoiding (moralEdge G (ancestorRegion G (X ∪ Y ∪ C))) C) x y

/-- First arrow followed by a directed walk whose sources are outside K.
In a DAG these directed walks are paths. -/
def boundary (G : Arrow V) (K : Set V) (y : V) : Set V :=
  {x | x ∈ K ∧ ∃ z, G x z ∧ Reach (fun u v => G u v ∧ u ∉ K) z y}

theorem boundary_mono_on_old_vertices {G : Arrow V} {K L : Set V}
    (sub : K ⊆ L) {x y : V} (hx : x ∈ K) (hf : x ∈ boundary G L y) :
    x ∈ boundary G K y := by
  obtain ⟨_, z, e, path⟩ := hf
  exact ⟨hx, z, e, ReflTransGen.mono (fun _ _ h => ⟨h.1, fun hu => h.2 (sub hu)⟩) _ _ path⟩

theorem outside_reach {G : Arrow V} {K : Set V} (hK : Ancestral G K)
    {u v : V} (hu : u ∉ K) (h : Reach G u v) :
    Reach (fun a b => G a b ∧ a ∉ K) u v := by
  induction h with
  | refl => exact .refl
  | tail path e ih => exact ih.tail ⟨e, fun hv => hu (hK.of_reach path hv)⟩

/-- An ancestral region can be cut off in the ancestral moral graph by
conditioning on its outward boundary toward the query target. -/
theorem separates_of_boundaries {G : Arrow V} {K C X Y : Set V}
    (hK : Ancestral G K) (hX : X ⊆ K) (hY : ∀ y ∈ Y, y ∉ K) (hC : C ⊆ K)
    (cover : ∀ y ∈ Y, boundary G K y ⊆ C) :
    DSeparated G X Y C := by
  let D := ancestorRegion G (X ∪ Y ∪ C)
  have reaches_target {v : V} (hv : v ∈ D) (hout : v ∉ K) :
      ∃ y ∈ Y, Reach G v y := by
    obtain ⟨z, hz, p⟩ := hv
    rcases hz with (hz | hz) | hz
    · exact (hout (hK.of_reach p (hX hz))).elim
    · exact ⟨z, hz, p⟩
    · exact (hout (hK.of_reach p (hC hz))).elim
  have closed {u v : V} (edge : avoiding (moralEdge G D) C u v) (hu : u ∈ K) : v ∈ K := by
    by_contra hv
    obtain ⟨⟨_, hvD, ee⟩, hnot, _⟩ := edge
    apply hnot
    rcases ee with e | e | ⟨z, hzD, euz, evz⟩
    · obtain ⟨y, hYy, path⟩ := reaches_target hvD hv
      exact cover y hYy ⟨hu, v, e, outside_reach hK hv path⟩
    · exact (hv (hK e hu)).elim
    · have hz : z ∉ K := fun h => hv (hK evz h)
      obtain ⟨y, hYy, path⟩ := reaches_target hzD hz
      exact cover y hYy ⟨hu, z, euz, outside_reach hK hz path⟩
  intro x hx y hy walk
  apply hY y hy
  have stays {v : V} (p : Reach (avoiding (moralEdge G D) C) x v) : v ∈ K := by
    induction p with
    | refl => exact hX hx
    | tail _ edge ih => exact closed edge ih
  exact stays walk

theorem separates_of_boundary {G : Arrow V} {K C : Set V} {x y : V}
    (hK : Ancestral G K) (hx : x ∈ K) (hy : y ∉ K) (hC : C ⊆ K)
    (cover : boundary G K y ⊆ C) :
    DSeparated G {x} {y} C :=
  separates_of_boundaries hK (fun _ h => (show _ = x from h) ▸ hx)
    (fun _ h => (show _ = y from h) ▸ hy) hC
    (fun _ h => (show _ = y from h) ▸ cover)

/-- Every nonempty finite set in a DAG contains a vertex with no directed
path to another vertex of the set. -/
theorem exists_directed_maximal {G : Arrow V} (acyclic : ∀ v, ¬ Directed G v v)
    [DecidableEq V] (D : Finset V) (nonempty : D.Nonempty) :
    ∃ v ∈ D, ∀ w ∈ D, ¬ Directed G v w := by
  classical
  induction D using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert a S ha ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨u, hu, max⟩ := ih hn
      by_cases p : Directed G u a
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro w hw q
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact acyclic w q
        · exact max w hw (p.trans q)
      · refine ⟨u, Finset.mem_insert_of_mem hu, ?_⟩
        intro w hw q
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact p q
        · exact max w hw q
    · have e : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst S
      refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro w hw q
      have eq : w = a := Finset.mem_singleton.mp hw
      subst w
      exact acyclic a q

structure Schedule (V : Type*) (m : ℕ) where
  graph : Arrow V
  acyclic : ∀ v, ¬ Directed graph v v
  action : Fin m → V
  action_injective : Function.Injective action
  outcome : V
  outcome_not_action : ∀ i, action i ≠ outcome
  terminal : ∀ v, ¬ graph outcome v
  ordered : ∀ i j : Fin m, i < j → ¬ Directed graph (action j) (action i)

namespace Schedule

variable {m : ℕ} (M : Schedule V m)

def covariates : Set V := {v | v ≠ M.outcome ∧ ∀ i, v ≠ M.action i}

def covariateGraph : Arrow V := fun x y =>
  M.graph x y ∧ (∀ i, x ≠ M.action i) ∧ (∀ i, y ≠ M.action i)

def future (i : Fin m) : Set V := {x | ∃ j : Fin m, i < j ∧ x = M.action j}

def past (i : Fin m) : Set V := {x | ∃ j : Fin m, j < i ∧ x = M.action j}

def actionPrefix (i : Fin m) : Set V := {x | ∃ j : Fin m, j ≤ i ∧ x = M.action j}

def doFuture (i : Fin m) : Arrow V := fun x y => M.graph x y ∧ y ∉ M.future i

def properVertex (i : Fin m) (v : V) : Prop :=
  Directed (M.doFuture i) (M.action i) v ∧ Reach (M.doFuture i) v M.outcome

def properBackdoor (i : Fin m) : Arrow V := fun x y =>
  M.doFuture i x y ∧ ¬ (x = M.action i ∧ Reach (M.doFuture i) y M.outcome)

def eligible (i : Fin m) : Set V :=
  {v | v ∈ M.covariates ∧
    (∀ j : Fin m, i < j → ¬ Reach M.graph (M.action j) v) ∧
    (∀ u, M.properVertex i u → ¬ Reach (M.doFuture i) u v)}

def eligibleBy (i : Fin m) : Set V := {v | ∃ j : Fin m, j ≤ i ∧ v ∈ M.eligible j}

def frontier (i : Fin m) : Set V := boundary M.covariateGraph (M.eligibleBy i) M.outcome

def candidate (i : Fin m) : Set V := {x | x ∈ M.frontier i ∧ ∀ j : Fin m, j < i →
  x ∉ M.frontier j}

def cumulative (S : Fin m → Set V) (i : Fin m) : Set V := {x | ∃ j : Fin m, j ≤ i ∧ x ∈ S j}

def admissible (S : Fin m → Set V) : Prop :=
  (∀ i j, i < j → ∀ x ∈ S i, x ∉ S j) ∧
  (∀ i, S i ⊆ M.eligible i) ∧
  ∀ i, DSeparated (M.properBackdoor i) {M.action i} {M.outcome}
    (M.past i ∪ cumulative S i)

theorem doFuture_sub (i : Fin m) : M.doFuture i ≤ M.graph := fun _ _ h => h.1

theorem eligible_monotone {i j : Fin m} (ij : i ≤ j) : M.eligible i ⊆ M.eligible j := by
  intro v hv
  obtain ⟨cov, hf, hc⟩ := hv
  refine ⟨cov, fun k hk => hf k (lt_of_le_of_lt ij hk), ?_⟩
  intro u hu p
  rcases eq_or_lt_of_le ij with rfl | hn
  · exact hc u hu p
  · exact hf j hn <| (TransGen.mono (M.doFuture_sub j) _ _ hu.1).to_reflTransGen.trans
      (ReflTransGen.mono (M.doFuture_sub j) _ _ p)

theorem eligibleBy_eq (i : Fin m) : M.eligibleBy i = M.eligible i := by
  ext x
  exact ⟨fun ⟨j, hji, hx⟩ => M.eligible_monotone hji hx, fun hx => ⟨i, le_rfl, hx⟩⟩

theorem frontier_monotone_on_old_vertices {i j : Fin m} (hij : i ≤ j) {x : V}
    (hx : x ∈ M.eligibleBy i) (ho : x ∈ M.frontier j) : x ∈ M.frontier i :=
  boundary_mono_on_old_vertices (K := M.eligibleBy i) (L := M.eligibleBy j)
    (fun {_} ⟨k, hk, hv⟩ => ⟨k, le_trans hk hij, hv⟩) hx ho

theorem candidate_first_eligible {i : Fin m} {x : V} (hx : x ∈ M.candidate i) :
    x ∈ M.eligible i ∧ ∀ j : Fin m, j < i → x ∉ M.eligible j := by
  refine ⟨M.eligibleBy_eq i ▸ hx.1.1, ?_⟩
  intro j ji hj
  exact hx.2 j ji (M.frontier_monotone_on_old_vertices ji.le ⟨j, le_rfl, hj⟩ hx.1)

theorem candidate_disjoint (i j : Fin m) (h : i < j) :
    ∀ x ∈ M.candidate i, x ∉ M.candidate j :=
  fun _ hi hj => hj.2 i h hi.1

theorem frontier_sub_cumulative {i : Fin m} : M.frontier i ⊆ cumulative M.candidate i := by
  classical
  intro x hx
  let hasFrontier (k : ℕ) : Prop := ∃ j : Fin m, j.val = k ∧ x ∈ M.frontier j
  have he : ∃ k, hasFrontier k := ⟨i.val, i, rfl, hx⟩
  obtain ⟨j, hj, hfront⟩ := Nat.find_spec he
  refine ⟨j, ?_, hfront, ?_⟩
  · exact Fin.le_def.mpr (hj ▸ Nat.find_min' he ⟨i, rfl, hx⟩)
  · intro k hk h
    have hd := Nat.find_min' he ⟨k, rfl, h⟩
    rw [← hj] at hd
    exact (not_le_of_gt (Fin.lt_def.mp hk)) hd

theorem past_union_history_excludes_future {S : Fin m → Set V}
    (eligible : ∀ i, S i ⊆ M.eligible i) {i j : Fin m} (hij : i < j) {x : V}
    (hx : x ∈ cumulative S i) : ¬ Reach M.graph (M.action j) x := by
  obtain ⟨k, hki, hs⟩ := hx
  exact (eligible k hs).2.1 j (lt_of_le_of_lt hki hij)

end Schedule
end SequentialAdjustment.Graphical
