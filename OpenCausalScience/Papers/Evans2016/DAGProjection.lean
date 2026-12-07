module
public import OpenCausalScience.Papers.Evans2016.MarginalizedDAG

/-! # Latent projections of DAGs

Evans (2016), "Graphs for margins of Bayesian networks", Scandinavian
Journal of Statistics 43(3), 625–648, https://doi.org/10.1111/sjos.12194.
Checked against arXiv:1408.1809v2 (21 August 2015), the remark after
Definition 4.4 on p. 12, https://arxiv.org/pdf/1408.1809v2#page=12, and
the discussion of Verma's latent projection in §6.1, p. 21,
https://arxiv.org/pdf/1408.1809v2#page=21

For a DAG with vertices `V ∪ U`, a set `W ⊆ V` with two or more vertices
shares a hidden common cause exactly when some unobserved vertex reaches
every member of `W` by a directed path through unobserved vertices.
`face_project_ofDAG_iff` proves this characterization, and
`bidirected_project_ofDAG_iff` recovers Verma's bidirected edges as the
two-vertex faces. A bounded search decides directed paths through `U`,
so faces and edges of these projections can be evaluated.
`face_project_ofDAG_iff_generated` lists generators of the faces, and
`project_ofDAG_eq_ofArrows` reduces equality with a drawn mDAG to
finitely many evaluable conditions.
-/

namespace OpenCausalScience.Papers.Evans2016.DAGProjection

open MarginalizedDAG MarginalizedDAG.MDAG

@[expose] public section

variable {n : Nat}

instance (D : DAG n) : DecidableRel (ofDAG D).edge := fun u v =>
  inferInstanceAs (Decidable (D.edge u v = true))

/-- Directed reachability through `U` within `fuel` arrows. -/
def reachThrough (D : DAG n) (U : VertexSet n) (a : Fin n) : Nat → Fin n → Bool
  | 0, _ => false
  | fuel + 1, b => D.edge a b ||
      (List.finRange n).any fun x => U x && D.edge x b && reachThrough D U a fuel x

theorem reachThrough_sound {D : DAG n} {U : VertexSet n} {a : Fin n} :
    ∀ {fuel : Nat} {b : Fin n}, reachThrough D U a fuel b = true → (ofDAG D).LatentPath U a b
  | 0, _, found => by simp [reachThrough] at found
  | fuel + 1, b, found => by
    simp only [reachThrough, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at found
    rcases found with edge | ⟨x, ⟨inU, edge⟩, rest⟩
    · exact .arrow edge
    · exact .extend (reachThrough_sound rest) inU edge

theorem reachThrough_complete {D : DAG n} {U : VertexSet n} {a b : Fin n}
    (path : (ofDAG D).LatentPath U a b) :
    ∀ {fuel : Nat}, D.rank b < fuel → reachThrough D U a fuel b = true := by
  induction path with
  | @arrow b edge =>
    intro fuel bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      have direct : D.edge a b = true := edge
      simp [reachThrough, direct]
  | @extend x b _ inU edge ih =>
    intro fuel bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      have direct : D.edge x b = true := edge
      have step := D.edge_increases x b direct
      have rest := ih (fuel := fuel) (by omega)
      simp only [reachThrough, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true]
      exact .inr ⟨x, ⟨inU, direct⟩, rest⟩

theorem latentPath_ofDAG_iff {D : DAG n} {U : VertexSet n} {a b : Fin n} :
    (ofDAG D).LatentPath U a b ↔ reachThrough D U a (D.rank b + 1) b = true :=
  ⟨fun path => reachThrough_complete path (Nat.lt_succ_self _), reachThrough_sound⟩

instance (D : DAG n) (U : VertexSet n) (a b : Fin n) : Decidable ((ofDAG D).LatentPath U a b) :=
  decidable_of_iff _ latentPath_ofDAG_iff.symm

instance (D : DAG n) (U : VertexSet n) (b w : Fin n) : Decidable ((ofDAG D).Reaches U b w) :=
  inferInstanceAs (Decidable (b = w ∨ (U b = true ∧ (ofDAG D).LatentPath U b w)))

theorem edge_project_ofDAG_iff (D : DAG n) (keep : VertexSet n) (a b : Fin n) :
    ((ofDAG D).project keep).edge a b ↔
      keep a = true ∧ keep b = true ∧ (ofDAG D).LatentPath ((ofDAG D).latent keep) a b := by
  constructor
  · rintro ⟨keptA, keptB, path⟩
    exact ⟨by simpa [ofDAG] using keptA, by simpa [ofDAG] using keptB, path⟩
  · rintro ⟨keptA, keptB, path⟩
    exact ⟨by simp [ofDAG, keptA], by simp [ofDAG, keptB], path⟩

/-- The remark after Definition 4.4: in a DAG, `W` shares a hidden common cause
with respect to the unobserved vertices when it is a single vertex or when an
unobserved vertex reaches all of `W` through unobserved vertices. -/
theorem face_project_ofDAG_iff (D : DAG n) (keep W : VertexSet n) :
    ((ofDAG D).project keep).face W ↔
      (∃ v, W v = true) ∧ (∀ v, W v = true → keep v = true) ∧
        (AtMostOne W ∨ ∃ a, keep a = false ∧
          ∀ w, W w = true → (ofDAG D).LatentPath ((ofDAG D).latent keep) a w) := by
  constructor
  · rintro ⟨nonempty, inside, B, ⟨x, _, isX⟩, _, sources⟩
    have kept : ∀ v, W v = true → keep v = true := fun v member => by
      simpa [ofDAG] using inside v member
    refine ⟨nonempty, kept, ?_⟩
    rcases Bool.eq_false_or_eq_true (keep x) with keptX | hiddenX
    · refine .inl fun u v inU inV => ?_
      have toX : ∀ w, W w = true → w = x := by
        intro w member
        obtain ⟨b, inB, reach⟩ := sources w member
        have bIsX := (isX b).mp inB
        subst bIsX
        rcases reach with same | ⟨hidden, _⟩
        · exact same.symm
        · simp [MDAG.latent, ofDAG, keptX] at hidden
      rw [toX u inU, toX v inV]
    · refine .inr ⟨x, hiddenX, fun w member => ?_⟩
      obtain ⟨b, inB, reach⟩ := sources w member
      have bIsX := (isX b).mp inB
      subst bIsX
      rcases reach with same | ⟨_, path⟩
      · subst same
        rw [kept _ member] at hiddenX
        contradiction
      · exact path
  · rintro ⟨⟨w₀, member⟩, kept, small | ⟨a, hidden, paths⟩⟩
    · refine ⟨⟨w₀, member⟩, fun v inW => by simp [ofDAG, kept v inW], single w₀,
        ⟨w₀, rfl, fun _ => single_eq_true⟩, ?_, ?_⟩
      · intro v inB
        rw [single_eq_true.mp inB]
        exact .inr member
      · intro w inW
        exact ⟨w₀, single_eq_true.mpr rfl, .inl (small w₀ w member inW)⟩
    · have hiddenA : (ofDAG D).latent keep a = true := by simp [MDAG.latent, ofDAG, hidden]
      refine ⟨⟨w₀, member⟩, fun v inW => by simp [ofDAG, kept v inW], single a,
        ⟨a, rfl, fun _ => single_eq_true⟩, ?_, ?_⟩
      · intro v inB
        rw [single_eq_true.mp inB]
        exact .inl hiddenA
      · intro w inW
        exact ⟨a, single_eq_true.mpr rfl, .inr ⟨hiddenA, paths w inW⟩⟩

instance (D : DAG n) (keep : VertexSet n) : DecidableRel ((ofDAG D).project keep).edge :=
  fun a b => decidable_of_iff _ (edge_project_ofDAG_iff D keep a b).symm

instance (D : DAG n) (keep : VertexSet n) : DecidablePred ((ofDAG D).project keep).face :=
  fun W => decidable_of_iff _ (face_project_ofDAG_iff D keep W).symm

/-- The retained vertices reached from `a` by a directed path through unobserved
vertices, or no vertex when `a` is retained. -/
def reachedFrom (D : DAG n) (keep : VertexSet n) (a : Fin n) : VertexSet n := fun v =>
  !keep a && reachThrough D ((ofDAG D).latent keep) a (D.rank v + 1) v

/-- The faces of `p(D, V)` are generated by the sets `reachedFrom D keep a`. -/
theorem face_project_ofDAG_iff_generated (D : DAG n) (keep W : VertexSet n) :
    ((ofDAG D).project keep).face W ↔ GeneratedFace keep (reachedFrom D keep) W := by
  rw [face_project_ofDAG_iff]
  constructor
  · rintro ⟨nonempty, kept, small | ⟨a, hidden, paths⟩⟩
    · exact ⟨nonempty, kept, .inl small⟩
    · exact ⟨nonempty, kept, .inr ⟨a, fun w inW => by
        simp [reachedFrom, hidden, latentPath_ofDAG_iff.mp (paths w inW)]⟩⟩
  · rintro ⟨⟨w₀, member⟩, kept, small | ⟨a, covered⟩⟩
    · exact ⟨⟨w₀, member⟩, kept, .inl small⟩
    · have hidden : keep a = false := by
        have reached := covered w₀ member
        simp only [reachedFrom, Bool.and_eq_true, Bool.not_eq_true'] at reached
        exact reached.1
      refine ⟨⟨w₀, member⟩, kept, .inr ⟨a, hidden, fun w inW => latentPath_ofDAG_iff.mpr ?_⟩⟩
      have reached := covered w inW
      simp only [reachedFrom, Bool.and_eq_true] at reached
      exact reached.2

/-- A latent projection of a DAG equals a drawn mDAG once the edges agree and the
generators `gens` and the sets `reachedFrom D keep a` cover each other. Every
hypothesis can be evaluated. -/
theorem project_ofDAG_eq_ofArrows {k : Nat} (D : DAG n) (keep : VertexSet n) (arrows : DAG n)
    (gens : Fin k → VertexSet n)
    (edge : ∀ u v, ((ofDAG D).project keep).edge u v ↔ (ofArrows keep arrows gens).edge u v)
    (cover₁ : ∀ a, AtMostOne (fun v => reachedFrom D keep a v && keep v) ∨
      ∃ j, ∀ v, reachedFrom D keep a v = true → keep v = true → gens j v = true)
    (cover₂ : ∀ j, AtMostOne (fun v => gens j v && keep v) ∨
      ∃ a, ∀ v, gens j v = true → keep v = true → reachedFrom D keep a v = true) :
    (ofDAG D).project keep = ofArrows keep arrows gens := by
  apply MDAG.ext'
  · intro v
    simp [MDAG.project, ofDAG, ofArrows]
  · exact edge
  · intro W
    rw [face_project_ofDAG_iff_generated]
    exact generatedFace_iff_of_cover keep _ gens cover₁ cover₂ W

/-- Verma's latent projection (§6.1): the projected bidirected edge `u ↔ v`
joins two retained vertices with an unobserved common ancestor through
unobserved vertices. -/
theorem bidirected_project_ofDAG_iff (D : DAG n) (keep : VertexSet n) (u v : Fin n) :
    ((ofDAG D).project keep).Bidirected u v ↔ u ≠ v ∧ keep u = true ∧ keep v = true ∧
      ∃ a, keep a = false ∧ (ofDAG D).LatentPath ((ofDAG D).latent keep) a u ∧
        (ofDAG D).LatentPath ((ofDAG D).latent keep) a v := by
  rw [MDAG.Bidirected, face_project_ofDAG_iff]
  constructor
  · rintro ⟨different, _, kept, small | ⟨a, hidden, paths⟩⟩
    · exact absurd (small u v (pair_eq_true.mpr (.inl rfl)) (pair_eq_true.mpr (.inr rfl)))
        different
    · exact ⟨different, kept u (pair_eq_true.mpr (.inl rfl)), kept v (pair_eq_true.mpr (.inr rfl)),
        a, hidden, paths u (pair_eq_true.mpr (.inl rfl)), paths v (pair_eq_true.mpr (.inr rfl))⟩
  · rintro ⟨different, keptU, keptV, a, hidden, pathU, pathV⟩
    refine ⟨different, ⟨u, pair_eq_true.mpr (.inl rfl)⟩, ?_, .inr ⟨a, hidden, ?_⟩⟩
    · intro w member
      rcases pair_eq_true.mp member with same | same
      · exact same ▸ keptU
      · exact same ▸ keptV
    · intro w member
      rcases pair_eq_true.mp member with same | same
      · exact same ▸ pathU
      · exact same ▸ pathV

end

end OpenCausalScience.Papers.Evans2016.DAGProjection
