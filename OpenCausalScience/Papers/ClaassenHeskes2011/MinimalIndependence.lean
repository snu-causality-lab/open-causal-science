module
public import OpenCausalScience.Papers.Chickering2002.CommonSink

/-! # Minimal conditional (in)dependence and ancestral relations

Claassen and Heskes, *A logical characterization of constraint-based causal
discovery*, UAI 2011, [arXiv:1202.3711](https://arxiv.org/abs/1202.3711)
(10-page proceedings version). Section 2.1 (p. 2) writes
`X ⊥⊥ Y | W ∪ [Z]` for independence given `W ∪ Z` together with dependence
given `W ∪ Z'` for every proper subset `Z'` of `Z`, and `X ⊥̸⊥ Y | W ∪ [Z]`
for the dual statement. Lemma 2 (p. 4) states, for a node `Z` and the set `S`
of selection nodes,

1. `X ⊥⊥ Y | W ∪ [Z] ⊢ Z ⇒ (X ∪ Y ∪ W ∪ S)`,
2. `X ⊥̸⊥ Y | W ∪ [Z] ⊢ Z ⇏ (X ∪ Y ∪ W ∪ S)`,

with the special case `X ⊥⊥ Y | [W ∪ Z] ⊢ Z ⇒ (X ∪ Y ∪ S)`. Example 1 (p. 4)
combines the two rules.

The DAG has observed, latent and selection vertices. Every observed statement
also conditions on `S`, so under the Markov and faithfulness assumptions of
the paper `X ⊥⊥ Y | W` is d-separation of `X` and `Y` by `W ∪ S`. Here `X`
and `Y` may be sets, and `z ⇒ T` is a nonempty directed path from `z` into
`T`. The proofs use the ancestral moral graph of `Moralization` instead of the
path argument of Appendix A.
-/

namespace OpenCausalScience.Papers.ClaassenHeskes2011.MinimalIndependence

open Discovery Probability.CI Moralization
open KimEtAl2026.BayesBallCorrectness
open Chickering2002

@[expose] public section

variable {n : Nat}

/-- `X ⊥⊥ Y | W` in the selected population: `W ∪ S` d-separates `X` and `Y`. -/
def SelectedIndependent (G : DAG n) (S X Y W : Mask n) : Prop :=
  GraphCI G X Y (union W S)

/-- `z ⇒ T`: a nonempty directed path from `z` to a vertex of `T`. -/
def Causes (G : DAG n) (z : Fin n) (T : Mask n) : Prop :=
  ∃ t, T t = true ∧ G.DirectedWalk z t

/-- Minimal conditional independence `X ⊥⊥ Y | W ∪ [Z]`. -/
def MinimalIndependence (G : DAG n) (S X Y W Z : Mask n) : Prop :=
  SelectedIndependent G S X Y (union W Z) ∧
    ∀ Z', Subset Z' Z → Z' ≠ Z → ¬ SelectedIndependent G S X Y (union W Z')

/-- Minimal conditional dependence `X ⊥̸⊥ Y | W ∪ [Z]`. -/
def MinimalDependence (G : DAG n) (S X Y W Z : Mask n) : Prop :=
  ¬ SelectedIndependent G S X Y (union W Z) ∧
    ∀ Z', Subset Z' Z → Z' ≠ Z → SelectedIndependent G S X Y (union W Z')

private theorem union_eq_true {A B : Mask n} {v : Fin n} :
    union A B v = true ↔ A v = true ∨ B v = true :=
  Bool.or_eq_true_iff

private theorem union_eq_false {A B : Mask n} {v : Fin n} :
    union A B v = false ↔ A v = false ∧ B v = false :=
  Bool.or_eq_false_iff

private theorem single_of_ne {z v : Fin n} (ne : v ≠ z) : single z v = false := by
  simpa [single] using ne

private theorem union_empty_right (A : Mask n) : union A empty = A := by
  funext v
  simp [union, empty]

private theorem union_single_of_ne {W S : Mask n} {z v : Fin n} (ne : v ≠ z) :
    union (union W (single z)) S v = union W S v := by
  simp [union, single_of_ne ne]

private theorem union_single_of_mem {W S : Mask n} {z : Fin n}
    (mem : union W S z = true) : union (union W (single z)) S = union W S := by
  funext v
  by_cases vz : v = z
  · subst vz
    show ((W v || (v == v)) || S v) = union W S v
    simp only [beq_self_eq_true, Bool.or_true, Bool.true_or]
    exact mem.symm
  · exact union_single_of_ne vz

private theorem union_single_of_union {W S : Mask n} {z v : Fin n}
    (h : union W S v = true) : union (union W (single z)) S v = true := by
  rcases union_eq_true.mp h with h | h
  · exact union_eq_true.mpr (.inl (union_eq_true.mpr (.inl h)))
  · exact union_eq_true.mpr (.inr h)

private theorem union_of_union_single {W S : Mask n} {z v : Fin n}
    (h : union (union W (single z)) S v = false) : union W S v = false := by
  obtain ⟨left, right⟩ := union_eq_false.mp h
  exact union_eq_false.mpr ⟨(union_eq_false.mp left).1, right⟩

private theorem eq_empty_of_proper_subset_single {Z' : Mask n} {z : Fin n}
    (sub : Subset Z' (single z)) (proper : Z' ≠ single z) : Z' = empty := by
  funext v
  cases hv : Z' v with
  | false => rfl
  | true =>
    exfalso
    have vz : v = z := by simpa [single] using sub v hv
    subst vz
    apply proper
    funext u
    cases hu : Z' u with
    | false =>
      by_cases uv : u = v
      · subst uv
        rw [hv] at hu
        cases hu
      · exact (single_of_ne uv).symm
    | true => exact (sub u hu).symm

private theorem empty_ne_single (z : Fin n) : (empty : Mask n) ≠ single z := by
  intro h
  have := congrFun h z
  simp [empty, single] at this

/-- For a single node the only proper subset is empty, as in Lemma 2. -/
theorem minimal_independence_single_iff {G : DAG n} {S X Y W : Mask n} {z : Fin n} :
    MinimalIndependence G S X Y W (single z) ↔
      SelectedIndependent G S X Y (union W (single z)) ∧
        ¬ SelectedIndependent G S X Y W := by
  constructor
  · rintro ⟨independent, below⟩
    refine ⟨independent, ?_⟩
    have h := below empty (fun _ h => by simp [empty] at h) (empty_ne_single z)
    rwa [union_empty_right] at h
  · rintro ⟨independent, dependent⟩
    refine ⟨independent, fun Z' sub proper => ?_⟩
    rw [eq_empty_of_proper_subset_single sub proper, union_empty_right]
    exact dependent

/-- For a single node the only proper subset is empty, as in Lemma 2. -/
theorem minimal_dependence_single_iff {G : DAG n} {S X Y W : Mask n} {z : Fin n} :
    MinimalDependence G S X Y W (single z) ↔
      ¬ SelectedIndependent G S X Y (union W (single z)) ∧
        SelectedIndependent G S X Y W := by
  constructor
  · rintro ⟨dependent, below⟩
    refine ⟨dependent, ?_⟩
    have h := below empty (fun _ h => by simp [empty] at h) (empty_ne_single z)
    rwa [union_empty_right] at h
  · rintro ⟨dependent, independent⟩
    refine ⟨dependent, fun Z' sub proper => ?_⟩
    rw [eq_empty_of_proper_subset_single sub proper, union_empty_right]
    exact independent

private theorem walk_trans {G : DAG n} {u v w : Fin n}
    (first : G.DirectedWalk u v) (second : G.DirectedWalk v w) : G.DirectedWalk u w := by
  induction second with
  | single edge => exact .extend first edge
  | extend _ edge ih => exact .extend ih edge

private theorem ancestor_walk {G : DAG n} {u v w : Fin n}
    (first : Ancestor G u v) (second : G.DirectedWalk v w) : G.DirectedWalk u w := by
  rcases first with rfl | path
  · exact second
  · exact walk_trans path second

private theorem causes_mono {G : DAG n} {z : Fin n} {T T' : Mask n}
    (sub : Subset T T') (causes : Causes G z T) : Causes G z T' := by
  obtain ⟨t, ht, path⟩ := causes
  exact ⟨t, sub t ht, path⟩

private theorem transfer_walk {G : DAG n} {Q R : Query G}
    (relevant : ∀ v, Q.relevant v → R.relevant v)
    (outside : ∀ v, Q.relevant v → Q.condition.member v = false →
      R.condition.member v = false)
    {x y : Fin n} (walk : Q.MoralWalk x y) : R.MoralWalk x y := by
  induction walk with
  | nil v => exact .nil v
  | cons edge _ ih =>
    refine .cons ⟨relevant _ edge.sourceRelevant, relevant _ edge.targetRelevant,
      outside _ edge.sourceRelevant edge.sourceOutside,
      outside _ edge.targetRelevant edge.targetOutside, edge.distinct, ?_⟩ ih
    rcases edge.connection with forward | backward | ⟨c, rel, first, second⟩
    · exact .inl forward
    · exact .inr (.inl backward)
    · exact .inr (.inr ⟨c, relevant c rel, first, second⟩)

/-- A d-connection of `X` and `Y` given `C` gives one given `D` when every
ancestor of `X ∪ Y ∪ C` is an ancestor of `X ∪ Y ∪ D` and no such ancestor
outside `C` lies in `D`. -/
private theorem dependent_transfer {G : DAG n} {X Y C D : Mask n}
    (outsideC : ∀ v, X v = true ∨ Y v = true → C v = false)
    (outsideD : ∀ v, X v = true ∨ Y v = true → D v = false)
    (relevant : ∀ v w, X w = true ∨ Y w = true ∨ C w = true → Ancestor G v w →
      ∃ w', (X w' = true ∨ Y w' = true ∨ D w' = true) ∧ Ancestor G v w')
    (excluded : ∀ v w, X w = true ∨ Y w = true ∨ C w = true → Ancestor G v w →
      C v = false → D v = false)
    (dependent : ¬ GraphCI G X Y C) : ¬ GraphCI G X Y D := by
  intro independent
  apply dependent
  intro connected
  apply independent
  let QC : Query G := ⟨X, Y, Conditioning.ofPredicate G C⟩
  let QD : Query G := ⟨X, Y, Conditioning.ofPredicate G D⟩
  obtain ⟨x, y, hx, hy, walk⟩ :=
    (Query.dConnection_iff_moralConnection QC
      (fun v h => outsideC v (.inl h)) (fun v h => outsideC v (.inr h))).mp connected
  have moved : QD.MoralWalk x y := by
    refine transfer_walk (Q := QC) (R := QD) (fun v rv => ?_) (fun v rv out => ?_) walk
    · obtain ⟨w, hw, ancestor⟩ := (Query.relevant_iff QC v).mp rv
      obtain ⟨w', hw', ancestor'⟩ := relevant v w hw ancestor
      exact (Query.relevant_iff QD v).mpr ⟨w', hw', ancestor'⟩
    · obtain ⟨w, hw, ancestor⟩ := (Query.relevant_iff QC v).mp rv
      exact excluded v w hw ancestor out
  exact (Query.dConnection_iff_moralConnection QD
    (fun v h => outsideD v (.inl h)) (fun v h => outsideD v (.inr h))).mpr
    ⟨x, y, hx, hy, moved⟩

private theorem mem_target {X Y W S : Mask n} {w : Fin n}
    (h : X w = true ∨ Y w = true ∨ union W S w = true) :
    union (union X Y) (union W S) w = true := by
  rcases h with h | h | h
  · exact union_eq_true.mpr (.inl (union_eq_true.mpr (.inl h)))
  · exact union_eq_true.mpr (.inl (union_eq_true.mpr (.inr h)))
  · exact union_eq_true.mpr (.inr h)

private theorem target_cases {X Y W S : Mask n} {w : Fin n}
    (h : union (union X Y) (union W S) w = true) :
    X w = true ∨ Y w = true ∨ union W S w = true := by
  rcases union_eq_true.mp h with h | h
  · rcases union_eq_true.mp h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr h)

private theorem ne_of_outside {X : Mask n} {z v : Fin n} (zX : X z = false)
    (hv : X v = true) : v ≠ z := by
  rintro rfl
  rw [zX] at hv
  cases hv

/-- Lemma 2, rule 1: if `z` makes `X` and `Y` minimally independent given `W`
(with `S` conditioned throughout), then `z ⇒ (X ∪ Y ∪ W ∪ S)`. -/
theorem causes_of_minimal_independence {G : DAG n} {S X Y W : Mask n} {z : Fin n}
    (disjointX : Disjoint X (union W S)) (disjointY : Disjoint Y (union W S))
    (zX : X z = false) (zY : Y z = false)
    (minimal : MinimalIndependence G S X Y W (single z)) :
    Causes G z (union (union X Y) (union W S)) := by
  obtain ⟨independent, dependent⟩ := minimal_independence_single_iff.mp minimal
  have zOutside : union W S z = false := by
    cases h : union W S z with
    | false => rfl
    | true =>
      apply absurd _ dependent
      have same := union_single_of_mem h
      unfold SelectedIndependent at independent ⊢
      rw [same] at independent
      exact independent
  apply Classical.byContradiction
  intro notCauses
  have outsideX : ∀ v, X v = true ∨ Y v = true → v ≠ z := by
    rintro v (hv | hv)
    · exact ne_of_outside zX hv
    · exact ne_of_outside zY hv
  refine dependent_transfer (C := union W S) (D := union (union W (single z)) S)
    (fun v hv => hv.elim (disjointX v) (disjointY v)) (fun v hv => ?_)
    (fun v w hw ancestor => ⟨w, ?_, ancestor⟩) (fun v w hw ancestor out => ?_)
    dependent independent
  · rw [union_single_of_ne (outsideX v hv)]
    exact hv.elim (disjointX v) (disjointY v)
  · rcases hw with hw | hw | hw
    · exact .inl hw
    · exact .inr (.inl hw)
    · exact .inr (.inr (union_single_of_union hw))
  · have vz : v ≠ z := by
      rintro rfl
      rcases ancestor with rfl | path
      · rcases hw with hw | hw | hw
        · exact ne_of_outside zX hw rfl
        · exact ne_of_outside zY hw rfl
        · rw [zOutside] at hw
          cases hw
      · exact notCauses ⟨w, mem_target hw, path⟩
    rw [union_single_of_ne vz]
    exact out

/-- Lemma 2, rule 2: if `z` makes `X` and `Y` minimally dependent given `W`
(with `S` conditioned throughout), then `z ⇏ (X ∪ Y ∪ W ∪ S)`. -/
theorem not_causes_of_minimal_dependence {G : DAG n} {S X Y W : Mask n} {z : Fin n}
    (disjointX : Disjoint X (union W S)) (disjointY : Disjoint Y (union W S))
    (zX : X z = false) (zY : Y z = false)
    (minimal : MinimalDependence G S X Y W (single z)) :
    ¬ Causes G z (union (union X Y) (union W S)) := by
  obtain ⟨dependent, independent⟩ := minimal_dependence_single_iff.mp minimal
  rintro ⟨t, ht, path⟩
  refine dependent_transfer (C := union (union W (single z)) S) (D := union W S)
    (fun v hv => ?_) (fun v hv => hv.elim (disjointX v) (disjointY v))
    (fun v w hw ancestor => ?_) (fun _ _ _ _ out => union_of_union_single out)
    dependent independent
  · have vz : v ≠ z := by
      rcases hv with hv | hv
      · exact ne_of_outside zX hv
      · exact ne_of_outside zY hv
    rw [union_single_of_ne vz]
    exact hv.elim (disjointX v) (disjointY v)
  · rcases hw with hw | hw | hw
    · exact ⟨w, .inl hw, ancestor⟩
    · exact ⟨w, .inr (.inl hw), ancestor⟩
    · by_cases wz : w = z
      · subst wz
        exact ⟨t, target_cases ht, .inr (ancestor_walk ancestor path)⟩
      · rw [union_single_of_ne wz] at hw
        exact ⟨w, .inr (.inr hw), ancestor⟩

private theorem rank_bound (G : DAG n) : ∃ B, ∀ v, G.rank v < B := by
  suffices h : ∀ l : List (Fin n), ∃ B, ∀ v ∈ l, G.rank v < B by
    obtain ⟨B, hB⟩ := h (List.finRange n)
    exact ⟨B, fun v => hB v (List.mem_finRange v)⟩
  intro l
  induction l with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨G.rank a + 1 + B, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · have := hB v hv
      omega

private theorem union_remove_single {W Z : Mask n} {z : Fin n} (hz : Z z = true) :
    union (union W (diff Z (single z))) (single z) = union W Z := by
  funext v
  by_cases vz : v = z
  · subst vz
    show ((W v || (Z v && !(v == v))) || (v == v)) = (W v || Z v)
    simp [hz]
  · show ((W v || (Z v && !single z v)) || single z v) = (W v || Z v)
    simp [single_of_ne vz]

private theorem remove_single_ne {Z : Mask n} {z : Fin n} (hz : Z z = true) :
    diff Z (single z) ≠ Z := by
  intro h
  have := congrFun h z
  simp [diff, single, hz] at this

private theorem remove_disjoint {X W Z S : Mask n} {z : Fin n}
    (disjoint : Disjoint X (union (union W Z) S)) :
    Disjoint X (union (union W (diff Z (single z))) S) := by
  intro v hv
  obtain ⟨left, right⟩ := union_eq_false.mp (disjoint v hv)
  obtain ⟨w, zv⟩ := union_eq_false.mp left
  refine union_eq_false.mpr ⟨union_eq_false.mpr ⟨w, ?_⟩, right⟩
  show (Z v && !single z v) = false
  rw [zv]
  rfl

private theorem outside_of_mem {X W Z S : Mask n} {z : Fin n}
    (disjoint : Disjoint X (union (union W Z) S)) (hz : Z z = true) : X z = false := by
  cases h : X z with
  | false => rfl
  | true =>
    have := disjoint z h
    rw [union_eq_false, union_eq_false, hz] at this
    exact Bool.noConfusion this.1.2

/-- Lemma 2, rule 1, for a set `Z`: if `X ⊥⊥ Y | W ∪ [Z]`, then every node of
`Z` satisfies `z ⇒ (X ∪ Y ∪ W ∪ S)`. -/
theorem causes_of_minimal_independence_set {G : DAG n} {S X Y W Z : Mask n}
    (disjointX : Disjoint X (union (union W Z) S))
    (disjointY : Disjoint Y (union (union W Z) S))
    (minimal : MinimalIndependence G S X Y W Z) :
    ∀ z, Z z = true → Causes G z (union (union X Y) (union W S)) := by
  have step : ∀ z, Z z = true →
      Causes G z (union (union X Y) (union (union W (diff Z (single z))) S)) := by
    intro z hz
    refine causes_of_minimal_independence (remove_disjoint disjointX)
      (remove_disjoint disjointY) (outside_of_mem disjointX hz) (outside_of_mem disjointY hz)
      (minimal_independence_single_iff.mpr ⟨?_, ?_⟩)
    · rw [SelectedIndependent, union_remove_single hz]
      exact minimal.1
    · exact minimal.2 _ (subset_diff_left Z (single z)) (remove_single_ne hz)
  obtain ⟨B, bound⟩ := rank_bound G
  have main : ∀ k z, Z z = true → B - G.rank z ≤ k →
      Causes G z (union (union X Y) (union W S)) := by
    intro k
    induction k with
    | zero =>
      intro z _ h
      have := bound z
      omega
    | succ k ih =>
      intro z hz h
      obtain ⟨t, ht, path⟩ := step z hz
      rcases target_cases ht with ht | ht | ht
      · exact ⟨t, mem_target (.inl ht), path⟩
      · exact ⟨t, mem_target (.inr (.inl ht)), path⟩
      · rcases union_eq_true.mp ht with ht | ht
        · rcases union_eq_true.mp ht with ht | ht
          · exact ⟨t, mem_target (.inr (.inr (union_eq_true.mpr (.inl ht)))), path⟩
          · have tz : Z t = true := subset_diff_left Z (single z) t ht
            have lt := G.rank_lt_of_directedWalk path
            have := bound t
            obtain ⟨u, hu, rest⟩ := ih t tz (by omega)
            exact ⟨u, hu, walk_trans path rest⟩
        · exact ⟨t, mem_target (.inr (.inr (union_eq_true.mpr (.inr ht)))), path⟩
  exact fun z hz => main _ z hz (Nat.le_refl _)

/-- Lemma 2, special case: every node of a minimal separating set,
`X ⊥⊥ Y | [M]`, satisfies `z ⇒ (X ∪ Y ∪ S)`. -/
theorem causes_of_minimal_separating_set {G : DAG n} {S X Y M : Mask n}
    (disjointX : Disjoint X (union M S)) (disjointY : Disjoint Y (union M S))
    (minimal : MinimalIndependence G S X Y empty M) :
    ∀ z, M z = true → Causes G z (union (union X Y) S) := by
  have same : union (union empty M) S = union M S := by
    funext v
    simp [union, empty]
  intro z hz
  refine causes_mono (fun v hv => ?_)
    (causes_of_minimal_independence_set (W := empty) (same ▸ disjointX) (same ▸ disjointY)
      minimal z hz)
  rcases target_cases hv with hv | hv | hv
  · exact union_eq_true.mpr (.inl (union_eq_true.mpr (.inl hv)))
  · exact union_eq_true.mpr (.inl (union_eq_true.mpr (.inr hv)))
  · rcases union_eq_true.mp hv with hv | hv
    · simp [empty] at hv
    · exact union_eq_true.mpr (.inr hv)

/-- Lemma 2, rule 2, for a set `Z`: if `X ⊥̸⊥ Y | W ∪ [Z]`, then no node of
`Z` is an ancestor of `X ∪ Y ∪ W ∪ Z ∪ S`. -/
theorem not_causes_of_minimal_dependence_set {G : DAG n} {S X Y W Z : Mask n}
    (disjointX : Disjoint X (union (union W Z) S))
    (disjointY : Disjoint Y (union (union W Z) S))
    (minimal : MinimalDependence G S X Y W Z) :
    ∀ z, Z z = true → ¬ Causes G z (union (union X Y) (union (union W Z) S)) := by
  intro z hz ⟨t, ht, path⟩
  have notCauses := not_causes_of_minimal_dependence (remove_disjoint disjointX)
    (remove_disjoint disjointY) (outside_of_mem disjointX hz) (outside_of_mem disjointY hz)
    (minimal_dependence_single_iff.mpr ⟨by
      rw [SelectedIndependent, union_remove_single hz]
      exact minimal.1,
      minimal.2 _ (subset_diff_left Z (single z)) (remove_single_ne hz)⟩)
  apply notCauses
  refine ⟨t, ?_, path⟩
  have tz : t ≠ z := by
    rintro rfl
    exact G.no_directed_cycle t path
  rcases target_cases ht with ht | ht | ht
  · exact mem_target (.inl ht)
  · exact mem_target (.inr (.inl ht))
  · rcases union_eq_true.mp ht with ht | ht
    · rcases union_eq_true.mp ht with ht | ht
      · exact mem_target (.inr (.inr (union_eq_true.mpr
          (.inl (union_eq_true.mpr (.inl ht))))))
      · refine mem_target (.inr (.inr (union_eq_true.mpr
          (.inl (union_eq_true.mpr (.inr ?_))))))
        show (Z t && !single z t) = true
        rw [ht, single_of_ne tz]
        rfl
    · exact mem_target (.inr (.inr (union_eq_true.mpr (.inr ht))))

/-- Example 1 (p. 4): `X ⊥⊥ Y | [M]` and `X ⊥̸⊥ U | W ∪ [z]` for some `z ∈ M`
give `z ⇒ Y`. -/
theorem causes_right_of_minimal_pair {G : DAG n} {S X Y U W M : Mask n} {z : Fin n}
    (disjointXM : Disjoint X (union M S)) (disjointY : Disjoint Y (union M S))
    (disjointXW : Disjoint X (union W S)) (disjointU : Disjoint U (union W S))
    (zX : X z = false) (zU : U z = false) (hz : M z = true)
    (separating : MinimalIndependence G S X Y empty M)
    (dependent : MinimalDependence G S X U W (single z)) :
    Causes G z Y := by
  obtain ⟨t, ht, path⟩ :=
    causes_of_minimal_separating_set disjointXM disjointY separating z hz
  have blocked := not_causes_of_minimal_dependence disjointXW disjointU zX zU dependent
  rcases union_eq_true.mp ht with ht | ht
  · rcases union_eq_true.mp ht with ht | ht
    · exact absurd ⟨t, mem_target (.inl ht), path⟩ blocked
    · exact ⟨t, ht, path⟩
  · exact absurd ⟨t, mem_target (.inr (.inr (union_eq_true.mpr (.inr ht)))), path⟩ blocked

end

end OpenCausalScience.Papers.ClaassenHeskes2011.MinimalIndependence
