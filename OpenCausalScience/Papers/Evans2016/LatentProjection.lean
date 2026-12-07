module
public import OpenCausalScience.Papers.Evans2016.MarginalizedDAG

/-! # Proposition 4.9 and Theorem 4.10

Evans (2016), "Graphs for margins of Bayesian networks", Scandinavian
Journal of Statistics 43(3), 625–648, https://doi.org/10.1111/sjos.12194.
Checked against arXiv:1408.1809v2 (21 August 2015):
Proposition 4.9 and Theorem 4.10 on p. 14,
https://arxiv.org/pdf/1408.1809v2#page=14, and Lemma A.1 with the proof
of Theorem 4.10 in Appendix A.1, pp. 31–32,
https://arxiv.org/pdf/1408.1809v2#page=31

* `project_subgraph`: Proposition 4.9(a), latent projection is monotone.
* `project_canonical`: Proposition 4.9(b), `p(Ḡ, V) = G` for the canonical DAG.
* `project_ancestral`: Proposition 4.9(c), projection onto an ancestral set is
  the induced subgraph.
* `latentPath_project_iff` and `hiddenCommonCause_project_iff`: Lemma A.1.
* `project_project`, `project_order`: Theorem 4.10, the order of projection
  does not matter.

The retained sets need not lie inside the vertex set: `project G keep`
keeps the vertices of `G` satisfying `keep`, so `project_project` holds for
any two retained sets.
-/

namespace OpenCausalScience.Papers.Evans2016.LatentProjection

open MarginalizedDAG MarginalizedDAG.MDAG

@[expose] public section

variable {n : Nat}

/-! ## Proposition 4.9(a) -/

private theorem latent_of_subgraph {H G : MDAG n} (sub : H.Subgraph G) {keep : VertexSet n}
    {v : Fin n} (hidden : H.latent keep v = true) : G.latent keep v = true := by
  simp only [MDAG.latent, Bool.and_eq_true] at hidden ⊢
  exact ⟨sub.vertex v hidden.1, hidden.2⟩

private theorem latentPath_of_subgraph {H G : MDAG n} (sub : H.Subgraph G) {keep : VertexSet n}
    {a b : Fin n} (path : H.LatentPath (H.latent keep) a b) :
    G.LatentPath (G.latent keep) a b := by
  induction path with
  | arrow edge => exact .arrow (sub.edge edge)
  | extend _ hidden edge ih => exact .extend ih (latent_of_subgraph sub hidden) (sub.edge edge)

private theorem kept_of_subgraph {H G : MDAG n} (sub : H.Subgraph G) {keep : VertexSet n}
    {v : Fin n} (kept : (H.vertex v && keep v) = true) : (G.vertex v && keep v) = true := by
  simp only [Bool.and_eq_true] at kept ⊢
  exact ⟨sub.vertex v kept.1, kept.2⟩

/-- Proposition 4.9(a): `H ⊆ G` implies `p(H, V) ⊆ p(G, V)`. -/
theorem project_subgraph {H G : MDAG n} (sub : H.Subgraph G) (keep : VertexSet n) :
    (H.project keep).Subgraph (G.project keep) where
  vertex _ kept := kept_of_subgraph sub kept
  edge := fun ⟨keptA, keptB, path⟩ =>
    ⟨kept_of_subgraph sub keptA, kept_of_subgraph sub keptB, latentPath_of_subgraph sub path⟩
  face := by
    rintro W ⟨nonempty, inside, B, face, covered, sources⟩
    refine ⟨nonempty, fun v member => kept_of_subgraph sub (inside v member), B, sub.face face,
      fun v member => ?_, fun w member => ?_⟩
    · rcases covered v member with hidden | inW
      · exact .inl (latent_of_subgraph sub hidden)
      · exact .inr inW
    · obtain ⟨b, inB, reach⟩ := sources w member
      refine ⟨b, inB, ?_⟩
      rcases reach with same | ⟨hidden, path⟩
      · exact .inl same
      · exact .inr ⟨latent_of_subgraph sub hidden, latentPath_of_subgraph sub path⟩

/-! ## Proposition 4.9(c) -/

private theorem edge_of_ancestral {G : MDAG n} {A : VertexSet n} (ancestral : G.Ancestral A)
    {a b : Fin n} (path : G.LatentPath (G.latent A) a b) (inA : A b = true) : G.edge a b := by
  cases path with
  | arrow edge => exact edge
  | extend _ hidden edge =>
    have parent := ancestral edge inA
    simp [MDAG.latent, parent] at hidden

/-- Proposition 4.9(c): if `A` is ancestral then `p(G, A) = G_A`. -/
theorem project_ancestral {G : MDAG n} {A : VertexSet n} (ancestral : G.Ancestral A) :
    G.project A = G.induced A := by
  apply MDAG.ext'
  · intro _
    rfl
  · intro a b
    constructor
    · rintro ⟨keptA, keptB, path⟩
      have inA := (Bool.and_eq_true_iff.mp keptA).2
      have inB := (Bool.and_eq_true_iff.mp keptB).2
      exact ⟨edge_of_ancestral ancestral path inB, inA, inB⟩
    · rintro ⟨edge, inA, inB⟩
      obtain ⟨presentA, presentB⟩ := G.edge_vertex edge
      exact ⟨Bool.and_eq_true_iff.mpr ⟨presentA, inA⟩, Bool.and_eq_true_iff.mpr ⟨presentB, inB⟩,
        .arrow edge⟩
  · intro W
    constructor
    · rintro ⟨nonempty, inside, B, face, _, sources⟩
      have contained : ∀ w, W w = true → B w = true := by
        intro w member
        obtain ⟨b, inB, reach⟩ := sources w member
        rcases reach with same | ⟨hidden, path⟩
        · exact same ▸ inB
        · have inA := (Bool.and_eq_true_iff.mp (inside w member)).2
          have parent := ancestral (edge_of_ancestral ancestral path inA) inA
          simp [MDAG.latent, parent] at hidden
      exact ⟨G.complex.subset face nonempty contained,
        fun v member => (Bool.and_eq_true_iff.mp (inside v member)).2⟩
    · rintro ⟨face, inA⟩
      exact ⟨G.complex.nonempty face, fun v member =>
        Bool.and_eq_true_iff.mpr ⟨G.complex.subset_vertex face v member, inA v member⟩,
        W, face, fun _ member => .inr member, fun w member => ⟨w, member, .inl rfl⟩⟩

/-! ## Every face lies in a facet -/

private def size (B : VertexSet n) : Nat := (List.finRange n).countP B

private theorem countP_lt_of_mem {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ y ∈ l, p y = true → q y = true) → ∀ {x}, x ∈ l → q x = true →
      p x = false → l.countP p < l.countP q
  | [], _, _, member, _, _ => absurd member List.not_mem_nil
  | y :: l, sub, x, member, qx, px => by
    have sub' : ∀ z ∈ l, p z = true → q z = true :=
      fun z inL => sub z (List.mem_cons_of_mem _ inL)
    have mono := List.countP_mono_left sub'
    have py : p y = true → q y = true := sub y List.mem_cons_self
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp member with same | inL
    · subst same
      simp only [qx, px, Bool.false_eq_true, ↓reduceIte]
      omega
    · have strict := countP_lt_of_mem sub' inL qx px
      by_cases hp : p y = true
      · simp only [hp, py hp, ↓reduceIte]
        omega
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        split <;> omega

private theorem size_le (B : VertexSet n) : size B ≤ n := by
  have bound := List.countP_le_length (p := B) (l := List.finRange n)
  simpa [size] using bound

private theorem size_lt {A B : VertexSet n} (sub : ∀ v, A v = true → B v = true) {x : Fin n}
    (inB : B x = true) (notA : A x = false) : size A < size B :=
  countP_lt_of_mem (fun y _ => sub y) (List.mem_finRange x) inB notA

/-- Every bidirected face lies in a facet. -/
theorem exists_facet_superset (G : MDAG n) {B : VertexSet n} (face : G.face B) :
    ∃ F, G.IsFacet F ∧ ∀ v, B v = true → F v = true := by
  induction hm : n - size B using Nat.strongRecOn generalizing B with
  | ind m ih =>
    by_cases maximal : ∀ C, G.face C → (∀ v, B v = true → C v = true) →
        ∀ v, C v = true → B v = true
    · exact ⟨B, ⟨face, maximal⟩, fun _ member => member⟩
    · have larger : ∃ C, G.face C ∧ (∀ v, B v = true → C v = true) ∧
          ∃ v, C v = true ∧ B v = false := by
        apply Classical.byContradiction
        intro none
        apply maximal
        intro C faceC sub v inC
        cases inB : B v
        · exact absurd ⟨C, faceC, sub, v, inC, inB⟩ none
        · rfl
      obtain ⟨C, faceC, sub, v, inC, notB⟩ := larger
      have grows := size_lt sub inC notB
      have bounded := size_le C
      obtain ⟨F, facet, subF⟩ := ih (n - size C) (by omega) (B := C) faceC rfl
      exact ⟨F, facet, fun w member => subF w (sub w member)⟩

/-! ## Proposition 4.9(b) -/

variable {k : Nat}

private theorem canonical_edge_target {G : MDAG n} {facets : Fin k → VertexSet n}
    {u v : Fin (n + k)} (edge : (G.canonical facets).edge u v) : ∃ b, v = Fin.castAdd k b := by
  rcases edge with ⟨_, b, _, rfl, _⟩ | ⟨_, b, _, rfl, _, _⟩ <;> exact ⟨b, rfl⟩

private theorem canonical_observed_edge {G : MDAG n} {facets : Fin k → VertexSet n} {a b : Fin n}
    (edge : (G.canonical facets).edge (Fin.castAdd k a) (Fin.castAdd k b)) : G.edge a b := by
  rcases edge with ⟨a', b', sameA, sameB, edge⟩ | ⟨i, _, sameI, _, _, _⟩
  · rw [castAdd_injective sameA, castAdd_injective sameB]
    exact edge
  · exact absurd sameI (castAdd_ne_natAdd a i)

private theorem canonical_facet_edge {G : MDAG n} {facets : Fin k → VertexSet n} {i : Fin k}
    {b : Fin n} (edge : (G.canonical facets).edge (Fin.natAdd n i) (Fin.castAdd k b)) :
    facets i b = true ∧ G.vertex b = true := by
  rcases edge with ⟨a', _, sameA, _, _⟩ | ⟨j, b', sameI, sameB, inFacet, present⟩
  · exact absurd sameA.symm (castAdd_ne_natAdd a' i)
  · rw [natAdd_injective sameI, castAdd_injective sameB]
    exact ⟨inFacet, present⟩

private theorem canonical_latent_castAdd (G : MDAG n) (facets : Fin k → VertexSet n) (a : Fin n) :
    (G.canonical facets).latent (observed n k) (Fin.castAdd k a) = false := by
  simp [MDAG.latent, MDAG.canonical, observed]

private theorem canonical_latent_natAdd (G : MDAG n) (facets : Fin k → VertexSet n) (i : Fin k) :
    (G.canonical facets).latent (observed n k) (Fin.natAdd n i) = true := by
  simp [MDAG.latent, MDAG.canonical, observed]

private theorem last_edge {G : MDAG n} {U : VertexSet n} {a b : Fin n}
    (path : G.LatentPath U a b) : ∃ x, G.edge x b := by
  cases path with
  | arrow edge => exact ⟨a, edge⟩
  | extend _ _ edge => exact ⟨_, edge⟩

/-- No edge enters a facet vertex, so a directed path through facet vertices is one edge. -/
private theorem canonical_path_edge {G : MDAG n} {facets : Fin k → VertexSet n}
    {s t : Fin (n + k)}
    (path : (G.canonical facets).LatentPath ((G.canonical facets).latent (observed n k)) s t) :
    (G.canonical facets).edge s t := by
  cases path with
  | arrow edge => exact edge
  | extend front hidden _ =>
    obtain ⟨_, entering⟩ := last_edge front
    obtain ⟨b, rfl⟩ := canonical_edge_target entering
    rw [canonical_latent_castAdd] at hidden
    contradiction

private theorem observed_of_kept {G : MDAG n} {facets : Fin k → VertexSet n} {u : Fin (n + k)}
    (kept : ((G.canonical facets).vertex u && observed n k u) = true) :
    ∃ a, u = Fin.castAdd k a := by
  rcases vertex_cases u with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨a, rfl⟩
  · simp [observed] at kept

/-- Proposition 4.9(b) for any list `gens` of faces such that every face of
`G` has at most one vertex or lies in some member of `gens`. -/
theorem project_canonical_of_cover (G : MDAG n) (gens : Fin k → VertexSet n)
    (generatorFace : ∀ i, G.face (gens i))
    (cover : ∀ B, G.face B → AtMostOne B ∨ ∃ i, ∀ v, B v = true → gens i v = true) :
    (G.canonical gens).project (observed n k) = G.lift k := by
  apply MDAG.ext'
  · intro v
    rcases vertex_cases v with ⟨a, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [MDAG.project, MDAG.canonical, MDAG.lift, observed]
  · intro u v
    constructor
    · rintro ⟨keptU, keptV, path⟩
      have edge := canonical_path_edge path
      obtain ⟨a, rfl⟩ := observed_of_kept keptU
      obtain ⟨b, rfl⟩ := observed_of_kept keptV
      exact ⟨a, b, rfl, rfl, canonical_observed_edge edge⟩
    · rintro ⟨a, b, rfl, rfl, edge⟩
      obtain ⟨presentA, presentB⟩ := G.edge_vertex edge
      exact ⟨by simp [MDAG.canonical, observed, presentA], by simp [MDAG.canonical, observed, presentB],
        .arrow (.inl ⟨a, b, rfl, rfl, edge⟩)⟩
  · intro W
    constructor
    · rintro ⟨⟨w₀, member⟩, inside, B, ⟨x, present, isX⟩, _, sources⟩
      have absent : ∀ i, W (Fin.natAdd n i) = false := by
        intro i
        cases inW : W (Fin.natAdd n i)
        · rfl
        · have kept := inside _ inW
          simp [observed] at kept
      refine ⟨absent, ?_⟩
      obtain ⟨a₀, rfl⟩ := observed_of_kept (inside w₀ member)
      rcases vertex_cases x with ⟨c, rfl⟩ | ⟨i, rfl⟩
      · have inG : G.vertex c = true := by simpa [MDAG.canonical] using present
        apply G.complex.subset (G.complex.singleton inG) ⟨a₀, member⟩
        intro a inW
        obtain ⟨b, inB, reach⟩ := sources _ inW
        have bIsX := (isX b).mp inB
        subst bIsX
        rcases reach with same | ⟨hidden, _⟩
        · exact single_eq_true.mpr (castAdd_injective same).symm
        · rw [canonical_latent_castAdd] at hidden
          contradiction
      · apply G.complex.subset (generatorFace i) ⟨a₀, member⟩
        intro a inW
        obtain ⟨b, inB, reach⟩ := sources _ inW
        have bIsX := (isX b).mp inB
        subst bIsX
        rcases reach with same | ⟨_, path⟩
        · exact absurd same.symm (castAdd_ne_natAdd a i)
        · exact (canonical_facet_edge (canonical_path_edge path)).1
    · rintro ⟨absent, face⟩
      obtain ⟨a₀, member⟩ := G.complex.nonempty face
      have inside : ∀ v, W v = true → ((G.canonical gens).vertex v && observed n k v) = true := by
        intro v inW
        rcases vertex_cases v with ⟨a, rfl⟩ | ⟨i, rfl⟩
        · simpa [MDAG.canonical, observed] using G.complex.subset_vertex face a inW
        · rw [absent i] at inW
          contradiction
      refine ⟨⟨_, member⟩, inside, ?_⟩
      rcases cover _ face with small | ⟨i, covered⟩
      · refine ⟨single (Fin.castAdd k a₀), ⟨Fin.castAdd k a₀, ?_, fun _ => single_eq_true⟩, ?_, ?_⟩
        · simpa [MDAG.canonical] using G.complex.subset_vertex face a₀ member
        · intro v inB
          rw [single_eq_true.mp inB]
          exact .inr member
        · intro w inW
          rcases vertex_cases w with ⟨a, rfl⟩ | ⟨j, rfl⟩
          · refine ⟨Fin.castAdd k a₀, single_eq_true.mpr rfl, .inl ?_⟩
            rw [small a₀ a member inW]
          · rw [absent j] at inW
            contradiction
      · refine ⟨single (Fin.natAdd n i),
          ⟨Fin.natAdd n i, by simp, fun _ => single_eq_true⟩, ?_, ?_⟩
        · intro v inB
          rw [single_eq_true.mp inB]
          exact .inl (canonical_latent_natAdd G gens i)
        · intro w inW
          rcases vertex_cases w with ⟨a, rfl⟩ | ⟨j, rfl⟩
          · exact ⟨Fin.natAdd n i, single_eq_true.mpr rfl, .inr ⟨canonical_latent_natAdd G gens i,
              .arrow (.inr ⟨i, a, rfl, rfl, covered a inW, G.complex.subset_vertex face a inW⟩)⟩⟩
          · rw [absent j] at inW
            contradiction

/-- Proposition 4.9(b): `p(Ḡ, V) = G`, where `facets` lists the non-trivial
facets of `G` and `G.lift k` is `G` on the observed part of `Fin (n + k)`. -/
theorem project_canonical (G : MDAG n) (facets : Fin k → VertexSet n)
    (lists : G.ListsFacets facets) :
    (G.canonical facets).project (observed n k) = G.lift k := by
  apply project_canonical_of_cover G facets (fun i => (lists.facet i).1.1)
  intro B face
  obtain ⟨F, facet, sub⟩ := exists_facet_superset G face
  by_cases big : IsNontrivial F
  · obtain ⟨i, same⟩ := lists.complete F facet big
    exact .inr ⟨i, fun v inB => by rw [same v]; exact sub v inB⟩
  · refine .inl fun u v inU inV => ?_
    apply Classical.byContradiction
    intro different
    exact big ⟨u, v, different, sub u inU, sub v inV⟩

/-! ## Lemma A.1 and Theorem 4.10 -/

private theorem bool_first_latent {s k w : Bool} (h : (s && !k) = true) :
    (s && !(k && w)) = true := by
  cases s <;> cases k <;> cases w <;> simp_all

private theorem bool_second_latent {s k w : Bool} (h : ((s && k) && !w) = true) :
    (s && !(k && w)) = true := by
  cases s <;> cases k <;> cases w <;> simp_all

private theorem bool_latent_split {s k w : Bool} (h : (s && !(k && w)) = true) :
    (s && !k) = true ∨ ((s && k) && !w) = true := by
  cases s <;> cases k <;> cases w <;> simp_all

private theorem bool_second_of_not_first {s k w : Bool} (h : (s && !(k && w)) = true)
    (notFirst : (s && !k) = false) : ((s && k) && !w) = true := by
  cases s <;> cases k <;> cases w <;> simp_all

private theorem bool_kept_of_not_first {s k : Bool} (present : s = true)
    (notFirst : (s && !k) = false) : (s && k) = true := by
  cases s <;> cases k <;> simp_all

private theorem bool_assoc_mp {s k w : Bool} (h : ((s && k) && w) = true) :
    (s && (k && w)) = true := by
  rwa [← Bool.and_assoc]

private theorem bool_assoc_mpr {s k w : Bool} (h : (s && (k && w)) = true) :
    ((s && k) && w) = true := by
  rwa [Bool.and_assoc]

private theorem bool_and_left {s k w : Bool} (h : ((s && k) && w) = true) : (s && k) = true :=
  (Bool.and_eq_true_iff.mp h).1

private theorem first_latent_sub {G : MDAG n} {K V : VertexSet n} {v : Fin n}
    (hidden : G.latent K v = true) : G.latent (fun v => K v && V v) v = true :=
  bool_first_latent hidden

private theorem second_latent_sub {G : MDAG n} {K V : VertexSet n} {v : Fin n}
    (hidden : (G.project K).latent V v = true) : G.latent (fun v => K v && V v) v = true :=
  bool_second_latent hidden

private theorem latent_split {G : MDAG n} {K V : VertexSet n} {v : Fin n}
    (hidden : G.latent (fun v => K v && V v) v = true) :
    G.latent K v = true ∨ (G.project K).latent V v = true :=
  bool_latent_split hidden

/-- Follow a path through `U₁ ∪ U₂` and record its last vertex outside `U₂`,
the first set projected out (the proof of Lemma A.1(a)). -/
private theorem split_forward {G : MDAG n} {K V : VertexSet n} {a y : Fin n}
    (kept : (G.vertex a && K a) = true)
    (path : G.LatentPath (G.latent (fun v => K v && V v)) a y) :
    ∃ z, (z = a ∨ ((G.project K).latent V z = true ∧
        (G.project K).LatentPath ((G.project K).latent V) a z)) ∧
      G.LatentPath (G.latent K) z y := by
  induction path with
  | arrow edge => exact ⟨a, .inl rfl, .arrow edge⟩
  | @extend x _ _ hidden edge ih =>
    obtain ⟨z, start, front⟩ := ih
    rcases latent_split hidden with first | second
    · exact ⟨z, start, .extend front first edge⟩
    · have keptZ : (G.vertex z && K z) = true := by
        rcases start with same | ⟨hiddenZ, _⟩
        · exact same ▸ kept
        · exact bool_and_left hiddenZ
      have step : (G.project K).edge z x := ⟨keptZ, bool_and_left second, front⟩
      refine ⟨x, .inr ⟨second, ?_⟩, .arrow edge⟩
      rcases start with same | ⟨hiddenZ, pathZ⟩
      · subst same
        exact .arrow step
      · exact .extend pathZ hiddenZ step

/-- Lemma A.1(a): for retained endpoints, a directed path through all removed
vertices exists exactly when one exists in the intermediate projection. -/
theorem latentPath_project_iff (G : MDAG n) (K V : VertexSet n) {a b : Fin n}
    (keptA : (G.vertex a && K a) = true) (keptB : (G.vertex b && K b) = true) :
    G.LatentPath (G.latent (fun v => K v && V v)) a b ↔
      (G.project K).LatentPath ((G.project K).latent V) a b := by
  constructor
  · intro path
    obtain ⟨z, start, back⟩ := split_forward keptA path
    have keptZ : (G.vertex z && K z) = true := by
      rcases start with same | ⟨hiddenZ, _⟩
      · exact same ▸ keptA
      · exact bool_and_left hiddenZ
    have step : (G.project K).edge z b := ⟨keptZ, keptB, back⟩
    rcases start with same | ⟨hiddenZ, front⟩
    · subst same
      exact .arrow step
    · exact .extend front hiddenZ step
  · intro path
    clear keptB
    induction path with
    | arrow edge => exact edge.2.2.mono fun _ => first_latent_sub
    | extend _ hidden edge ih =>
      exact ih.trans (second_latent_sub hidden) (edge.2.2.mono fun _ => first_latent_sub)

/-- Find the first vertex outside `U₂` on a path through `U₁ ∪ U₂`. -/
private theorem split_first {G : MDAG n} {K V : VertexSet n} {b y : Fin n}
    (hidden : G.latent (fun v => K v && V v) b = true)
    (path : G.LatentPath (G.latent (fun v => K v && V v)) b y) :
    (∃ u, G.latent K u = false ∧ G.Reaches (G.latent K) b u ∧
        (u = y ∨ (G.latent (fun v => K v && V v) u = true ∧
          G.LatentPath (G.latent (fun v => K v && V v)) u y))) ∨
      (G.latent K b = true ∧ G.LatentPath (G.latent K) b y) := by
  induction path with
  | arrow edge =>
    rcases Bool.eq_false_or_eq_true (G.latent K b) with first | first
    · exact .inr ⟨first, .arrow edge⟩
    · exact .inl ⟨b, first, .inl rfl, .inr ⟨hidden, .arrow edge⟩⟩
  | @extend x _ _ hiddenX edge ih =>
    rcases ih with ⟨u, notFirst, front, same | ⟨hiddenU, back⟩⟩ | ⟨firstB, front⟩
    · subst same
      exact .inl ⟨u, notFirst, front, .inr ⟨hiddenX, .arrow edge⟩⟩
    · exact .inl ⟨u, notFirst, front, .inr ⟨hiddenU, .extend back hiddenX edge⟩⟩
    · rcases Bool.eq_false_or_eq_true (G.latent K x) with firstX | firstX
      · exact .inr ⟨firstB, .extend front firstX edge⟩
      · exact .inl ⟨x, firstX, .inr ⟨firstB, front⟩, .inr ⟨hiddenX, .arrow edge⟩⟩

private theorem reaches_vertex {G : MDAG n} {U : VertexSet n} {b u : Fin n}
    (present : G.vertex b = true) (reach : G.Reaches U b u) : G.vertex u = true := by
  rcases reach with same | ⟨_, path⟩
  · exact same ▸ present
  · exact path.target_vertex

/-- Lemma A.1(b): a nonempty set of retained vertices shares a hidden common
cause with respect to all removed vertices exactly when it shares one in the
intermediate projection. -/
theorem hiddenCommonCause_project_iff (G : MDAG n) (K V : VertexSet n) {W : VertexSet n}
    (nonempty : ∃ v, W v = true) (inside : ∀ v, W v = true → (G.vertex v && K v) = true) :
    G.HiddenCommonCause (G.latent (fun v => K v && V v)) W ↔
      (G.project K).HiddenCommonCause ((G.project K).latent V) W := by
  constructor
  · rintro ⟨B, face, covered, sources⟩
    classical
    let A : VertexSet n := fun u => decide ((G.vertex u && K u) = true ∧
      (∃ b, B b = true ∧ G.Reaches (G.latent K) b u) ∧
      ((G.project K).latent V u = true ∨ W u = true))
    have source : ∀ w, W w = true → ∃ u, A u = true ∧
        (G.project K).Reaches ((G.project K).latent V) u w := by
      intro w inW
      obtain ⟨b, inB, reach⟩ := sources w inW
      rcases reach with same | ⟨hidden, path⟩
      · subst same
        exact ⟨b, decide_eq_true ⟨inside b inW, ⟨b, inB, .inl rfl⟩, .inr inW⟩, .inl rfl⟩
      · have keptW := inside w inW
        have notFirstW : G.latent K w = false := by
          simp only [MDAG.latent, Bool.and_eq_true] at keptW ⊢
          simp [keptW.2]
        have found : ∃ u, G.latent K u = false ∧ G.Reaches (G.latent K) b u ∧
            (u = w ∨ (G.latent (fun v => K v && V v) u = true ∧
              G.LatentPath (G.latent (fun v => K v && V v)) u w)) := by
          rcases split_first hidden path with found | ⟨firstB, front⟩
          · exact found
          · exact ⟨w, notFirstW, .inr ⟨firstB, front⟩, .inl rfl⟩
        obtain ⟨u, notFirst, front, tail⟩ := found
        have presentB : G.vertex b = true := (Bool.and_eq_true_iff.mp hidden).1
        have keptU := bool_kept_of_not_first (reaches_vertex presentB front) notFirst
        rcases tail with same | ⟨hiddenU, back⟩
        · subst same
          exact ⟨u, decide_eq_true ⟨keptU, ⟨b, inB, front⟩, .inr inW⟩, .inl rfl⟩
        · have second := bool_second_of_not_first hiddenU notFirst
          exact ⟨u, decide_eq_true ⟨keptU, ⟨b, inB, front⟩, .inl second⟩,
            .inr ⟨second, (latentPath_project_iff G K V keptU keptW).mp back⟩⟩
    have marked : ∀ u, A u = true → ∃ b, (B b && (G.latent K b || A b)) = true ∧
        G.Reaches (G.latent K) b u := by
      intro u inA
      obtain ⟨_, ⟨b, inB, reach⟩, _⟩ := of_decide_eq_true inA
      refine ⟨b, ?_, reach⟩
      rcases reach with same | ⟨first, _⟩
      · subst same
        simp [inB, inA]
      · simp [inB, first]
    obtain ⟨w₀, inW₀⟩ := nonempty
    obtain ⟨u₀, inA₀, _⟩ := source w₀ inW₀
    obtain ⟨b₀, inC₀, _⟩ := marked u₀ inA₀
    refine ⟨A, ⟨⟨u₀, inA₀⟩, fun u inA => (of_decide_eq_true inA).1,
      fun v => B v && (G.latent K v || A v), ?_, ?_, marked⟩, ?_, source⟩
    · exact G.complex.subset face ⟨b₀, inC₀⟩ fun v inC => (Bool.and_eq_true_iff.mp inC).1
    · intro v inC
      simp only [Bool.and_eq_true, Bool.or_eq_true] at inC
      exact inC.2
    · intro u inA
      exact (of_decide_eq_true inA).2.2
  · rintro ⟨A, ⟨_, insideA, C, faceC, coveredC, sourcesC⟩, coveredA, sourcesA⟩
    refine ⟨C, faceC, fun c inC => ?_, fun w inW => ?_⟩
    · rcases coveredC c inC with first | inA
      · exact .inl (first_latent_sub first)
      · rcases coveredA c inA with second | inW
        · exact .inl (second_latent_sub second)
        · exact .inr inW
    · obtain ⟨a, inA, reachA⟩ := sourcesA w inW
      obtain ⟨c, inC, reachC⟩ := sourcesC a inA
      refine ⟨c, inC, ?_⟩
      rcases reachA with sameA | ⟨hiddenA, pathA⟩
      · subst sameA
        rcases reachC with sameC | ⟨hiddenC, pathC⟩
        · exact .inl sameC
        · exact .inr ⟨first_latent_sub hiddenC, pathC.mono fun _ => first_latent_sub⟩
      · have pathA' := (latentPath_project_iff G K V (insideA a inA) (inside w inW)).mpr pathA
        rcases reachC with sameC | ⟨hiddenC, pathC⟩
        · subst sameC
          exact .inr ⟨second_latent_sub hiddenA, pathA'⟩
        · exact .inr ⟨first_latent_sub hiddenC,
            (pathC.mono fun _ => first_latent_sub).trans (second_latent_sub hiddenA) pathA'⟩

/-- Theorem 4.10 for any two retained sets: projecting onto `K` and then onto
`V` is projecting onto `K ∩ V` at once. -/
theorem project_project (G : MDAG n) (K V : VertexSet n) :
    (G.project K).project V = G.project (fun v => K v && V v) := by
  apply MDAG.ext'
  · intro v
    exact Bool.and_assoc _ _ _
  · intro a b
    constructor
    · rintro ⟨keptA, keptB, path⟩
      exact ⟨bool_assoc_mp keptA, bool_assoc_mp keptB,
        (latentPath_project_iff G K V (bool_and_left keptA) (bool_and_left keptB)).mpr path⟩
    · rintro ⟨keptA, keptB, path⟩
      have keptA' := bool_assoc_mpr keptA
      have keptB' := bool_assoc_mpr keptB
      exact ⟨keptA', keptB',
        (latentPath_project_iff G K V (bool_and_left keptA') (bool_and_left keptB')).mp path⟩
  · intro W
    constructor
    · rintro ⟨nonempty, inside, cause⟩
      exact ⟨nonempty, fun v member => bool_assoc_mp (inside v member),
        (hiddenCommonCause_project_iff G K V nonempty
          fun v member => bool_and_left (inside v member)).mpr cause⟩
    · rintro ⟨nonempty, inside, cause⟩
      exact ⟨nonempty, fun v member => bool_assoc_mpr (inside v member),
        (hiddenCommonCause_project_iff G K V nonempty
          fun v member => bool_and_left (bool_assoc_mpr (inside v member))).mp cause⟩

/-- Theorem 4.10 with `V ⊆ K`: `p(p(G, K), V) = p(G, V)`. -/
theorem project_project_of_subset (G : MDAG n) {K V : VertexSet n}
    (sub : ∀ v, V v = true → K v = true) : (G.project K).project V = G.project V := by
  rw [project_project]
  congr 1
  funext v
  cases inV : V v
  · simp
  · simp [sub v inV]

/-- Theorem 4.10 as stated: `p(G, V) = p(p(G, V ∪ U₁), V) = p(p(G, V ∪ U₂), V)`. -/
theorem project_order (G : MDAG n) (V U₁ U₂ : VertexSet n) :
    G.project V = (G.project fun v => V v || U₁ v).project V ∧
      G.project V = (G.project fun v => V v || U₂ v).project V :=
  ⟨(project_project_of_subset G fun _ inV => by simp [inV]).symm,
    (project_project_of_subset G fun _ inV => by simp [inV]).symm⟩

/-- Projections commute. -/
theorem project_comm (G : MDAG n) (K V : VertexSet n) :
    (G.project K).project V = (G.project V).project K := by
  rw [project_project, project_project]
  congr 1
  funext v
  exact Bool.and_comm _ _

end

end OpenCausalScience.Papers.Evans2016.LatentProjection
