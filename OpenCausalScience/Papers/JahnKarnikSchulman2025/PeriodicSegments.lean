module
public import OpenCausalScience.Graph.MixedGraph
public import OpenCausalScience.Identification.FiniteContextMixture

/-! # Periodic segments and a hedge in Figure 3

Jahn, Karnik and Schulman (CLeaR 2025), Definitions 1–3 and 6–9.
Windows are induced segments. The proof of a hedge uses the printed
all-treatment inclusion and uses a single common root.

Source: https://proceedings.mlr.press/v275/jahn25a.html
-/

namespace OpenCausalScience.Papers.JahnKarnikSchulman2025.PeriodicSegments

open MixedGraph (Reach)
open Probability.FiniteSummation

@[expose] public section

structure Vertex where
  row : Nat
  time : Nat
  deriving DecidableEq, Repr

abbrev Edge := Vertex × Vertex

structure LagEdge where
  source : Nat
  target : Nat
  lag : Nat
  deriving Repr

def LagEdge.atTime (edge : LagEdge) (time : Nat) : Edge :=
  (⟨edge.source, time⟩, ⟨edge.target, time + edge.lag⟩)

def Vertex.shift (v : Vertex) (byTime : Nat) : Vertex :=
  ⟨v.row, v.time + byTime⟩

theorem at_time_shift (edge : LagEdge) (time offset : Nat) :
    edge.atTime (time + offset) =
      ((edge.atTime time).1.shift offset, (edge.atTime time).2.shift offset) := by
  simp [LagEdge.atTime, Vertex.shift, Nat.add_right_comm]

structure Edges where
  vertices : List Vertex
  directed : List Edge
  bidirected : List Edge

/-- List materialization of the induced segment. A bidirected template edge
is listed once, from its earlier endpoint for positive lag. -/
def segment (width lo hi : Nat) (directed bidirected : List LagEdge) : Edges :=
  let times := List.range' lo (hi + 1 - lo)
  let edges (template : List LagEdge) := times.flatMap fun t =>
    (template.filter fun e => e.source < width && e.target < width && t + e.lag ≤ hi).map
      fun e => e.atTime t
  ⟨times.flatMap fun t => (List.range width).map fun row => ⟨row, t⟩,
    edges directed, edges bidirected⟩

abbrev Edges.link (graph : Edges) (u v : Vertex) : Prop :=
  (u, v) ∈ graph.bidirected ∨ (v, u) ∈ graph.bidirected

def Edges.roots (graph : Edges) : List Vertex :=
  graph.vertices.filter fun v => !graph.directed.any (fun edge => edge.1 == v)

def Edges.subgraphOf (part whole : Edges) : Prop :=
  part.vertices ⊆ whole.vertices ∧ part.directed ⊆ whole.directed ∧
  ∀ u v, part.link u v → whole.link u v

def Edges.outDegreeAtMostOne (graph : Edges) : Prop :=
  ∀ v ∈ graph.vertices, (graph.directed.filter (fun edge => edge.1 == v)).length ≤ 1

/-- The common-root formulation of the C-forest clauses, for single-root
hedges. The ancestor condition is in the ambient graph after cutting
incoming directed edges to the full treatment set. -/
structure SingleRootHedge (ambient outer inner : Edges) (treatments : List Vertex)
    (outcome root : Vertex) : Prop where
  outer_within : outer.subgraphOf ambient
  inner_within : inner.subgraphOf outer
  treatment_outer : treatments ⊆ outer.vertices
  treatment_not_inner : ∀ x ∈ treatments, x ∉ inner.vertices
  outer_root : root ∈ outer.vertices
  inner_root : root ∈ inner.vertices
  shared_roots : outer.roots = [root] ∧ inner.roots = [root]
  outer_forest : outer.outDegreeAtMostOne
  inner_forest : inner.outDegreeAtMostOne
  outer_connections : ∀ v ∈ outer.vertices, Reach outer.link root v
  inner_connections : ∀ v ∈ inner.vertices, Reach inner.link root v
  root_ancestry : Reach (fun u v => (u, v) ∈ ambient.directed ∧ v ∉ treatments) root outcome

/-- A treatment with no incident bidirected edge rules out a literal
all-treatment hedge. The treatment must be reached from a common root
distinct from it. -/
theorem no_single_root_hedge_with_isolated_treatment
    {ambient outer inner : Edges} {treatments : List Vertex} {outcome root x : Vertex}
    (treated : x ∈ treatments) (isolated : ∀ u, ¬ ambient.link u x) :
    ¬ SingleRootHedge ambient outer inner treatments outcome root := by
  intro hedge
  have connected := hedge.outer_connections x (hedge.treatment_outer treated)
  have distinct : root ≠ x := by
    intro same
    exact (hedge.treatment_not_inner x treated) (same ▸ hedge.inner_root)
  cases connected with
  | refl => exact distinct rfl
  | extend _ edge => exact isolated _ (hedge.outer_within.2.2 _ _ edge)

def figure3Directed : List LagEdge := [⟨0, 2, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩]

def figure3Bidirected : List LagEdge := [⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨2, 2, 1⟩]

def figure3 (lo hi : Nat) : Edges := segment 3 lo hi figure3Directed figure3Bidirected

def figure3Input : Vertex := ⟨1, 1⟩

def figure3Outcome : Vertex := ⟨2, 2⟩

def figure3Outer : Edges :=
  let a : Vertex := ⟨0, 0⟩
  let z : Vertex := ⟨2, 1⟩
  ⟨[a, figure3Input, z, figure3Outcome],
   [(a, z), (figure3Input, figure3Outcome), (z, figure3Outcome)],
   [(a, figure3Input), (a, z), (z, figure3Outcome)]⟩

def figure3Inner : Edges := ⟨[figure3Outcome], [], []⟩

theorem figure3_hedge :
    SingleRootHedge (figure3 0 2) figure3Outer figure3Inner [figure3Input]
      figure3Outcome figure3Outcome := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, .refl _⟩
  · intro v hv
    simp only [figure3Outer, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro e he
    simp only [figure3Outer, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide +kernel
  · intro u v hv
    rcases hv with hv | hv <;>
      simp only [figure3Outer, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    all_goals rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · intro v hv
    simp only [figure3Inner, List.mem_singleton] at hv
    subst v
    decide +kernel
  · simp [figure3Inner]
  · simp [figure3Inner, Edges.link]
  · intro v hv
    simp only [List.mem_singleton] at hv
    subst v
    decide +kernel
  · intro v hv
    simp only [List.mem_singleton] at hv
    subst v
    decide +kernel
  · intro v hv
    simp only [figure3Outer, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro v hv
    simp only [figure3Inner, List.mem_singleton] at hv
    subst v
    decide +kernel
  · intro v hv
    have stepZ : Reach figure3Outer.link figure3Outcome ⟨2, 1⟩ :=
      .extend (.refl _) (by decide +kernel)
    have stepA : Reach figure3Outer.link figure3Outcome ⟨0, 0⟩ :=
      .extend stepZ (by decide +kernel)
    simp only [figure3Outer, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact stepA
    · exact .extend stepA (by decide +kernel)
    · exact stepZ
    · exact .refl _
  · intro v hv
    simp only [figure3Inner, List.mem_singleton] at hv
    subst v
    exact .refl _

def figure3OtherInner : Edges :=
  let a : Vertex := ⟨0, 0⟩
  let z : Vertex := ⟨2, 1⟩
  ⟨[a, z, figure3Outcome], [(a, z), (z, figure3Outcome)],
   [(a, z), (z, figure3Outcome)]⟩

theorem figure3_another_inner_forest :
    SingleRootHedge (figure3 0 2) figure3Outer figure3OtherInner [figure3Input]
      figure3Outcome figure3Outcome ∧ figure3OtherInner.vertices ≠ figure3Inner.vertices := by
  refine ⟨⟨figure3_hedge.outer_within, ⟨?_, ?_, ?_⟩, figure3_hedge.treatment_outer,
    ?_, figure3_hedge.outer_root, by decide +kernel, by decide +kernel,
    figure3_hedge.outer_forest, ?_, figure3_hedge.outer_connections, ?_,
    figure3_hedge.root_ancestry⟩, by decide +kernel⟩
  · intro v hv
    simp only [figure3OtherInner, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  · intro e he
    simp only [figure3OtherInner, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide +kernel
  · intro u v hv
    rcases hv with hv | hv <;>
      simp only [figure3OtherInner, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    all_goals rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · intro v hv
    simp only [List.mem_singleton] at hv
    subst v
    decide +kernel
  · intro v hv
    simp only [figure3OtherInner, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  · intro v hv
    have stepZ : Reach figure3OtherInner.link figure3Outcome ⟨2, 1⟩ :=
      .extend (.refl _) (by decide +kernel)
    simp only [figure3OtherInner, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact .extend stepZ (by decide +kernel)
    · exact stepZ
    · exact .refl _

theorem figure3_no_single_root_hedge_after_cut (outer inner : Edges) (root : Vertex) :
    ¬ SingleRootHedge (figure3 1 2) outer inner [figure3Input] figure3Outcome root := by
  apply no_single_root_hedge_with_isolated_treatment List.mem_cons_self
  intro u hu
  rcases hu with h | h <;>
    simp [figure3, segment, figure3Bidirected, LagEdge.atTime, figure3Input, List.range'] at h
  all_goals rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> contradiction

/-- A positive binary bow model with a fair hidden root. The two choices
are observationally indistinguishable and disagree under intervention. -/
def bow (second : Bool) : Identification.FiniteContextMixture.Model Unit Bool Bool Bool where
  contextWeight _ := 1
  latentWeight _ := 1/2
  treatment _ l x :=
    let p : Rat := if l then 3/4 else 1/4
    if x then p else 1-p
  outcome _ l x y :=
    let δ : Rat := if second then 1/16 else 1/8
    let p : Rat := if x then (if l then 1/2 - δ else 1/2 + 3*δ)
      else (if l then 1/2 - 3*δ else 1/2 + δ)
    if y then p else 1-p

def binary : List Bool := [false, true]

/-- Adjoin the independent fair treatment W, omitted by both mechanisms. -/
def extendedBowObserved (second x _w y : Bool) : Rat :=
  (1/2 : Rat) * Identification.FiniteContextMixture.contextCell (bow second) binary () x y

def extendedBowEffect (second x _w y : Bool) : Rat :=
  Identification.FiniteContextMixture.contextEffect (bow second) binary () x y

theorem bow_positive_and_normalized (second u x : Bool) :
    (∀ y, 0 < (bow second).outcome () u x y) ∧
    0 < (bow second).treatment () u x ∧
    sumOver binary ((bow second).outcome () u x) = 1 ∧
    sumOver binary ((bow second).treatment () u) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    cases second <;> cases u <;> cases x <;> cases y <;> decide +kernel
  all_goals cases second <;> cases u <;> cases x <;> decide +kernel

theorem positive_bows_with_isolated_treatment_disagree :
    (∀ x w y, extendedBowObserved false x w y = 1/8 ∧ extendedBowObserved true x w y = 1/8) ∧
    extendedBowEffect false true true true = 5/8 ∧
    extendedBowEffect true true true true = 9/16 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro x w y
  cases x <;> cases w <;> cases y <;> decide +kernel

/-- Independent copies in finitely many layers also have the same
observational mass. The single-layer intervention still disagrees. -/
theorem independent_layers_agree (layers : List (Bool × Bool × Bool)) :
    productOver layers (fun (x, w, y) => extendedBowObserved false x w y) =
      productOver layers (fun (x, w, y) => extendedBowObserved true x w y) := by
  apply product_congr
  rintro ⟨x, w, y⟩ _
  obtain ⟨one, two⟩ := positive_bows_with_isolated_treatment_disagree.1 x w y
  exact one.trans two.symm

end
end OpenCausalScience.Papers.JahnKarnikSchulman2025.PeriodicSegments
