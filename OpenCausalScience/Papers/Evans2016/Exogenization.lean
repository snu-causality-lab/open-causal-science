module
public import OpenCausalScience.Papers.Evans2016.MarginalizedDAG

/-! # Lemmas 4.11 and 4.12: graph reductions that keep the latent projection

Evans (2016), "Graphs for margins of Bayesian networks", Scandinavian
Journal of Statistics 43(3), 625–648, https://doi.org/10.1111/sjos.12194.
Checked against arXiv:1408.1809v2 (21 August 2015): Definition 3.6 on p. 9,
https://arxiv.org/pdf/1408.1809v2#page=9, and Lemmas 4.11 and 4.12 on p. 15,
https://arxiv.org/pdf/1408.1809v2#page=15

The proof of Theorem 4.13 reduces a DAG to the canonical DAG of its
projection. Lemma 4.11 and Lemma 4.12 show that each reduction step keeps
the latent projection; Lemmas 3.7–3.9 show that it keeps the marginal
model. Only the graph statements, Lemmas 4.11 and 4.12, are proved here.

`project_exogenize` proves Lemma 4.11 for an mDAG and any retained set
that excludes `u`; the paper states it for a DAG with one unobserved
vertex. `project_remove_exogenous` proves Lemma 4.12. Its alternative
`ch(w) ⊆ ch(u)` requires `u ≠ w`, which the statement leaves implicit.
-/

namespace OpenCausalScience.Papers.Evans2016.Exogenization

open MarginalizedDAG MarginalizedDAG.MDAG

@[expose] public section

variable {n : Nat}

private theorem edge_ne {G : MDAG n} {a b : Fin n} (edge : G.edge a b) : a ≠ b := by
  obtain ⟨rank, increases⟩ := G.acyclic
  intro same
  subst same
  exact Nat.lt_irrefl _ (increases edge)

/-! ## Lemma 4.11 -/

/-- Definition 3.6 for an mDAG: join every parent of `u` to every child of `u`
and delete the edges into `u`. The faces are unchanged; for a DAG this is the
exogenized DAG `r(D, u)`. -/
def exogenize (G : MDAG n) (u : Fin n) : MDAG n where
  vertex := G.vertex
  edge a b := (G.edge a b ∧ b ≠ u) ∨ (G.edge a u ∧ G.edge u b)
  face := G.face
  edge_vertex := by
    rintro a b (⟨edge, _⟩ | ⟨intoU, outOfU⟩)
    · exact G.edge_vertex edge
    · exact ⟨(G.edge_vertex intoU).1, (G.edge_vertex outOfU).2⟩
  acyclic := by
    obtain ⟨rank, increases⟩ := G.acyclic
    refine ⟨rank, ?_⟩
    rintro a b (⟨edge, _⟩ | ⟨intoU, outOfU⟩)
    · exact increases edge
    · exact Nat.lt_trans (increases intoU) (increases outOfU)
  complex := G.complex

/-- In `exogenize G u` the vertex `u` has no parents. -/
theorem exogenize_no_parent (G : MDAG n) (u v : Fin n) : ¬ (exogenize G u).edge v u := by
  rintro (⟨_, different⟩ | ⟨_, outOfU⟩)
  · exact different rfl
  · exact edge_ne outOfU rfl

private theorem latent_of_edge {G : MDAG n} {keep : VertexSet n} {a u : Fin n}
    (edge : G.edge a u) (hidden : keep u = false) : G.latent keep u = true := by
  simp [MDAG.latent, (G.edge_vertex edge).2, hidden]

private theorem exogenize_forward {G : MDAG n} {u : Fin n} {keep : VertexSet n} {a y : Fin n}
    (path : G.LatentPath (G.latent keep) a y) :
    (y ≠ u → (exogenize G u).LatentPath (G.latent keep) a y) ∧
      (y = u → G.edge a u ∨ ∃ l, G.latent keep l = true ∧
        (exogenize G u).LatentPath (G.latent keep) a l ∧ G.edge l u) := by
  induction path with
  | @arrow y edge =>
    refine ⟨fun notU => .arrow (.inl ⟨edge, notU⟩), fun isU => ?_⟩
    subst isU
    exact .inl edge
  | @extend x y _ hiddenX edge ih =>
    obtain ⟨notUCase, isUCase⟩ := ih
    by_cases xIsU : x = u
    · subst xIsU
      refine ⟨fun _ => ?_, fun yIsU => absurd yIsU.symm (edge_ne edge)⟩
      rcases isUCase rfl with direct | ⟨l, hiddenL, front, intoU⟩
      · exact .arrow (.inr ⟨direct, edge⟩)
      · exact .extend front hiddenL (.inr ⟨intoU, edge⟩)
    · have front := notUCase xIsU
      refine ⟨fun notU => .extend front hiddenX (.inl ⟨edge, notU⟩), fun yIsU => ?_⟩
      subst yIsU
      exact .inr ⟨x, hiddenX, front, edge⟩

private theorem exogenize_backward {G : MDAG n} {u : Fin n} {keep : VertexSet n}
    (hidden : keep u = false) {a b : Fin n}
    (path : (exogenize G u).LatentPath (G.latent keep) a b) : G.LatentPath (G.latent keep) a b := by
  induction path with
  | arrow edge =>
    rcases edge with ⟨edge, _⟩ | ⟨intoU, outOfU⟩
    · exact .arrow edge
    · exact .extend (.arrow intoU) (latent_of_edge intoU hidden) outOfU
  | extend _ hiddenX edge ih =>
    rcases edge with ⟨edge, _⟩ | ⟨intoU, outOfU⟩
    · exact .extend ih hiddenX edge
    · exact .extend (.extend ih hiddenX intoU) (latent_of_edge intoU hidden) outOfU

private theorem exogenize_path_iff {G : MDAG n} {u : Fin n} {keep : VertexSet n}
    (hidden : keep u = false) {a b : Fin n} (notU : b ≠ u) :
    (exogenize G u).LatentPath (G.latent keep) a b ↔ G.LatentPath (G.latent keep) a b :=
  ⟨exogenize_backward hidden, fun path => (exogenize_forward path).1 notU⟩

private theorem ne_of_kept {G : MDAG n} {keep : VertexSet n} {u b : Fin n}
    (hidden : keep u = false) (kept : (G.vertex b && keep b) = true) : b ≠ u := by
  intro same
  subst same
  simp [hidden] at kept

/-- Lemma 4.11: exogenizing a projected-out vertex `u` keeps the latent projection. -/
theorem project_exogenize (G : MDAG n) (u : Fin n) (keep : VertexSet n) (hidden : keep u = false) :
    (exogenize G u).project keep = G.project keep := by
  apply MDAG.ext'
  · intro _
    rfl
  · intro a b
    constructor
    · rintro ⟨keptA, keptB, path⟩
      exact ⟨keptA, keptB, (exogenize_path_iff hidden (ne_of_kept hidden keptB)).mp path⟩
    · rintro ⟨keptA, keptB, path⟩
      exact ⟨keptA, keptB, (exogenize_path_iff hidden (ne_of_kept hidden keptB)).mpr path⟩
  · intro W
    constructor
    · rintro ⟨nonempty, inside, B, face, covered, sources⟩
      refine ⟨nonempty, inside, B, face, covered, fun w member => ?_⟩
      obtain ⟨b, inB, reach⟩ := sources w member
      refine ⟨b, inB, ?_⟩
      rcases reach with same | ⟨hiddenB, path⟩
      · exact .inl same
      · exact .inr ⟨hiddenB,
          (exogenize_path_iff hidden (ne_of_kept hidden (inside w member))).mp path⟩
    · rintro ⟨nonempty, inside, B, face, covered, sources⟩
      refine ⟨nonempty, inside, B, face, covered, fun w member => ?_⟩
      obtain ⟨b, inB, reach⟩ := sources w member
      refine ⟨b, inB, ?_⟩
      rcases reach with same | ⟨hiddenB, path⟩
      · exact .inl same
      · exact .inr ⟨hiddenB,
          (exogenize_path_iff hidden (ne_of_kept hidden (inside w member))).mpr path⟩

/-- Lemma 4.11 as stated, for a DAG: `p(D, V) = p(r(D, u), V)` with `V` the
vertices other than `u`. -/
theorem project_exogenize_ofDAG (D : DAG n) (u : Fin n) :
    (exogenize (ofDAG D) u).project (fun v => decide (v ≠ u)) =
      (ofDAG D).project (fun v => decide (v ≠ u)) :=
  project_exogenize _ u _ (by simp)

/-! ## Lemma 4.12 -/

/-- `w` is exogenous: a vertex with no parents whose singleton is a facet
(§4, after Definition 4.2). -/
def Exogenous (G : MDAG n) (w : Fin n) : Prop :=
  G.vertex w = true ∧ (∀ v, ¬ G.edge v w) ∧ G.IsFacet (single w)

/-- `G_{-w}`, the induced subgraph without `w`. -/
def removeVertex (G : MDAG n) (w : Fin n) : MDAG n := G.induced fun v => decide (v ≠ w)

private theorem removed_latent {G : MDAG n} {keep : VertexSet n} {w v : Fin n}
    (hidden : G.latent keep v = true) (different : v ≠ w) :
    (removeVertex G w).latent keep v = true := by
  simp only [MDAG.latent, Bool.and_eq_true, Bool.not_eq_true'] at hidden
  simp [MDAG.latent, removeVertex, MDAG.induced, hidden.1, hidden.2, different]

private theorem latent_of_removed {G : MDAG n} {keep : VertexSet n} {w v : Fin n}
    (hidden : (removeVertex G w).latent keep v = true) : G.latent keep v = true := by
  simp only [MDAG.latent, removeVertex, MDAG.induced, Bool.and_eq_true, Bool.not_eq_true']
    at hidden ⊢
  exact ⟨hidden.1.1, hidden.2⟩

private theorem path_of_removed {G : MDAG n} {keep : VertexSet n} {w a b : Fin n}
    (path : (removeVertex G w).LatentPath ((removeVertex G w).latent keep) a b) :
    G.LatentPath (G.latent keep) a b := by
  induction path with
  | arrow edge => exact .arrow edge.1
  | extend _ hidden edge ih => exact .extend ih (latent_of_removed hidden) edge.1

/-- A directed path that starts away from a vertex without parents avoids it. -/
private theorem removed_path {G : MDAG n} {keep : VertexSet n} {w a b : Fin n}
    (noParent : ∀ v, ¬ G.edge v w) (start : a ≠ w) (path : G.LatentPath (G.latent keep) a b) :
    (removeVertex G w).LatentPath ((removeVertex G w).latent keep) a b := by
  have target : ∀ {x y}, G.edge x y → y ≠ w := fun {x y} edge same => noParent x (same ▸ edge)
  induction path with
  | arrow edge => exact .arrow ⟨edge, by simpa using start, by simpa using target edge⟩
  | @extend x _ front hidden edge ih =>
    have notW : x ≠ w := by
      obtain ⟨_, entering⟩ : ∃ z, G.edge z x := by
        cases front with
        | arrow first => exact ⟨a, first⟩
        | extend _ _ last => exact ⟨_, last⟩
      exact target entering
    exact .extend ih (removed_latent hidden notW)
      ⟨edge, by simpa using notW, by simpa using target edge⟩

/-- Lemma 4.12: an exogenous projected-out vertex `w` whose children are at most
one vertex, or lie among the children of another projected-out vertex, can be
deleted without changing the latent projection. -/
theorem project_remove_exogenous (G : MDAG n) (keep : VertexSet n) {w : Fin n}
    (hidden : keep w = false) (exogenous : Exogenous G w)
    (redundant : (∀ c c', G.edge w c → G.edge w c' → c = c') ∨
      ∃ u, G.latent keep u = true ∧ u ≠ w ∧ ∀ c, G.edge w c → G.edge u c) :
    (removeVertex G w).project keep = G.project keep := by
  obtain ⟨presentW, noParent, _, onlyW⟩ := exogenous
  have notW : ∀ {v}, (G.vertex v && keep v) = true → v ≠ w := by
    intro v kept same
    subst same
    simp [hidden] at kept
  have keptIff : ∀ v, ((removeVertex G w).vertex v && keep v) = (G.vertex v && keep v) := by
    intro v
    by_cases same : v = w
    · subst same
      simp [hidden]
    · simp [removeVertex, MDAG.induced, same]
  apply MDAG.ext'
  · exact keptIff
  · intro a b
    constructor
    · rintro ⟨keptA, keptB, path⟩
      rw [keptIff] at keptA keptB
      exact ⟨keptA, keptB, path_of_removed path⟩
    · rintro ⟨keptA, keptB, path⟩
      exact ⟨by rw [keptIff]; exact keptA, by rw [keptIff]; exact keptB,
        removed_path noParent (notW keptA) path⟩
  · intro W
    constructor
    · rintro ⟨nonempty, inside, B, face, covered, sources⟩
      refine ⟨nonempty, fun v member => by rw [← keptIff]; exact inside v member, B, face.1,
        fun v inB => ?_, fun x member => ?_⟩
      · rcases covered v inB with hiddenV | inW
        · exact .inl (latent_of_removed hiddenV)
        · exact .inr inW
      · obtain ⟨b, inB, reach⟩ := sources x member
        refine ⟨b, inB, ?_⟩
        rcases reach with same | ⟨hiddenB, path⟩
        · exact .inl same
        · exact .inr ⟨latent_of_removed hiddenB, path_of_removed path⟩
    · rintro ⟨⟨x₀, member₀⟩, inside, B, face, covered, sources⟩
      have kept : ∀ v, W v = true → ((removeVertex G w).vertex v && keep v) = true :=
        fun v member => by rw [keptIff]; exact inside v member
      refine ⟨⟨x₀, member₀⟩, kept, ?_⟩
      by_cases inB : B w = true
      · -- The only source is `w`; replace it by its unique child or by `u`.
        have onlySource : ∀ b, B b = true → b = w := fun b inB' =>
          single_eq_true.mp (onlyW B face (fun v inSingle => (single_eq_true.mp inSingle) ▸ inB) b inB')
        have fromW : ∀ x, W x = true → G.LatentPath (G.latent keep) w x := by
          intro x member
          obtain ⟨b, inB', reach⟩ := sources x member
          have same := onlySource b inB'
          subst same
          rcases reach with same | ⟨_, path⟩
          · exact absurd same.symm (notW (inside x member))
          · exact path
        rcases redundant with unique | ⟨u, hiddenU, different, children⟩
        · obtain ⟨c, firstEdge, startC⟩ : ∃ c, G.edge w c ∧
              (W c = true ∨ G.latent keep c = true) := by
            rcases (fromW x₀ member₀).first_edge with direct | ⟨y, first, hiddenY, _⟩
            · exact ⟨x₀, direct, .inl member₀⟩
            · exact ⟨y, first, .inr hiddenY⟩
          have cNotW : c ≠ w := (edge_ne firstEdge).symm
          refine ⟨single c, ⟨G.complex.singleton (G.edge_vertex firstEdge).2,
            fun v inSingle => by simpa [single_eq_true.mp inSingle] using cNotW⟩,
            fun v inSingle => ?_, fun x member => ⟨c, single_eq_true.mpr rfl, ?_⟩⟩
          · rw [single_eq_true.mp inSingle]
            rcases startC with inW | hiddenC
            · exact .inr inW
            · exact .inl (removed_latent hiddenC cNotW)
          · rcases (fromW x member).first_edge with direct | ⟨y, first, hiddenY, rest⟩
            · exact .inl (unique c x firstEdge direct)
            · have same := unique c y firstEdge first
              subst same
              exact .inr ⟨removed_latent hiddenY cNotW, removed_path noParent cNotW rest⟩
        · refine ⟨single u, ⟨G.complex.singleton (Bool.and_eq_true_iff.mp hiddenU).1,
            fun v inSingle => by simpa [single_eq_true.mp inSingle] using different⟩,
            fun v inSingle => ?_, fun x member => ⟨u, single_eq_true.mpr rfl, ?_⟩⟩
          · rw [single_eq_true.mp inSingle]
            exact .inl (removed_latent hiddenU different)
          · have hiddenU' := removed_latent hiddenU different
            refine .inr ⟨hiddenU', removed_path noParent different ?_⟩
            rcases (fromW x member).first_edge with direct | ⟨y, first, hiddenY, rest⟩
            · exact .arrow (children x direct)
            · exact LatentPath.trans (.arrow (children y first)) hiddenY rest
      · -- `w` is not a source, so the same face works without `w`.
        have avoid : ∀ v, B v = true → v ≠ w := fun v inB' same => inB (same ▸ inB')
        refine ⟨B, ⟨face, fun v inB' => by simpa using avoid v inB'⟩, fun v inB' => ?_,
          fun x member => ?_⟩
        · rcases covered v inB' with hiddenV | inW
          · exact .inl (removed_latent hiddenV (avoid v inB'))
          · exact .inr inW
        · obtain ⟨b, inB', reach⟩ := sources x member
          refine ⟨b, inB', ?_⟩
          rcases reach with same | ⟨hiddenB, path⟩
          · exact .inl same
          · exact .inr ⟨removed_latent hiddenB (avoid b inB'),
              removed_path noParent (avoid b inB') path⟩

end

end OpenCausalScience.Papers.Evans2016.Exogenization
