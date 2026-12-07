module
public import OpenCausalScience.Papers.Tian2015.MGraph
public import OpenCausalScience.Probability.FiniteGraphoid
public import OpenCausalScience.Discovery.DAGGraphoid

/-! # MAR+, MAR* and graphical MAR

Tian (AISTATS 2015), "Missing at Random in Graphical Models", PMLR volume 38,
[Definitions 1–2 and Proposition 1](https://proceedings.mlr.press/v38/tian15.pdf#page=4),
[Theorem 1, items 1–3](https://proceedings.mlr.press/v38/tian15.pdf#page=5) and
[Lemma 1 of the appendix](https://proceedings.mlr.press/v38/tian15.pdf#page=7).
All coordinates of an assignment take values in one type `A`. An indicator
equal to the designated value `missing` marks a missing entry, as
`R_{V_i} = 1` does in the paper.

MAR+ is `R ⊥ (V_m ∪ U) | V_o`. MAR* asks, for the missingness pattern of
every assignment of positive mass, for `R ⊥ (V_mis ∪ U) | V_obs`.
Compatibility (each d-separation of disjoint vertex sets implies conditional
independence) turns G-MAR into MAR+. Weak union turns MAR+ into MAR* for
every finite distribution. The converse steps use separate premises. An all-missing
pattern of positive mass gives MAR* ⇒ MAR+ at once. Otherwise the iterated
generalized intersection rule needs intersection on substantive triples,
which follows from strict positivity of the substantive margin or from
faithfulness. Faithfulness also turns MAR+ into G-MAR. The iteration uses
the paper's convention that each variable in `V_m` is missing in some
assignment of positive mass. Rubin's event-level MAR is not formalized here.
-/

namespace OpenCausalScience.Papers.Tian2015.VariableLevelMAR

open OpenCausalScience Moralization Probability Probability.CI Probability.FiniteLaw
open Discovery Papers.KimEtAl2026.BayesBallCorrectness
open MGraph (MGraph Role)

@[expose] public section

variable {n : Nat} {A : Type} [DecidableEq A]

/-- The observed variables `V_obs = V_o ∪ (V_m \ M)` of a pattern whose
missing set is `M`. -/
def observedGiven (m : MGraph n) (M : Mask n) : Mask n :=
  fun v => m.observed v || (m.partiallyObserved v && !M v)

/-- The missing set `V_mis` of the pattern of an assignment. -/
def missingAt (m : MGraph n) (missing : A) (ω : Fin n → A) : Mask n :=
  fun v => m.partiallyObserved v && decide (ω (m.response v) = missing)

/-- Definition 2 (MAR+). -/
def MARPlus (m : MGraph n) (law : FiniteLaw (Fin n → A)) : Prop :=
  law.setIndependence m.indicator (union m.partiallyObserved m.latent) m.observed

/-- Definition 1 (MAR*). A pattern is possible when an assignment of positive
mass carries it. -/
def MARStar (m : MGraph n) (missing : A) (law : FiniteLaw (Fin n → A)) : Prop :=
  ∀ ω ∈ law.atoms, 0 < law.weight ω →
    law.setIndependence m.indicator (union (missingAt m missing ω) m.latent)
      (observedGiven m (missingAt m missing ω))

/-- Compatibility in Section 3: each d-separation of disjoint vertex sets
implies the conditional independence of their coordinates. -/
def Compatible (G : DAG n) (J : Relation n) : Prop :=
  ∀ X Y Z, Disjoint3 X Y Z →
    ¬ (⟨X, Y, Conditioning.ofPredicate G Z⟩ : Query G).DConnection → J X Y Z

/-- Strict positivity of the margin of the substantive variables `V_o ∪ V_m`
over the common value type. -/
def SubstantivePositive (m : MGraph n) (law : FiniteLaw (Fin n → A)) : Prop :=
  ∀ a : Fin n → A, 0 < law.mass (stratum m.substantive a)

/-- Every partially observed variable is missing in some assignment of
positive mass, as in the paper's definition of `V_m`. -/
def MissingSomewhere (m : MGraph n) (missing : A) (law : FiniteLaw (Fin n → A)) : Prop :=
  ∀ v, m.role v = .partiallyObserved →
    ∃ ω ∈ law.atoms, 0 < law.weight ω ∧ ω (m.response v) = missing

private theorem disjoint_of {X Y : Mask n} (h : ∀ v, X v = true → Y v = true → False) :
    Disjoint X Y := fun v hx => Bool.eq_false_iff.mpr (h v hx)

private theorem disjoint_union_left {X Y Z : Mask n} (xz : Disjoint X Z) (yz : Disjoint Y Z) :
    Disjoint (union X Y) Z :=
  fun v hv => (Bool.or_eq_true_iff.mp hv).elim (xz v) (yz v)

private theorem disjoint_union_right {X Y Z : Mask n} (xy : Disjoint X Y) (xz : Disjoint X Z) :
    Disjoint X (union Y Z) := (disjoint_union_left xy.symm xz.symm).symm

omit [DecidableEq A] in
/-- Theorem 1, item 1. -/
theorem mar_plus_of_gmar (m : MGraph n) (law : FiniteLaw (Fin n → A))
    (compatible : Compatible m.graph law.setIndependence) (gmar : m.GMAR) : MARPlus m law := by
  apply compatible _ _ _ ⟨?_, ?_, ?_⟩ ((m.gmar_iff_separated).mp gmar)
  · refine disjoint_of fun v hr hv => ?_
    have role := (m.indicator_iff v).mp hr
    simp [MGraph.partiallyObserved, MGraph.latent, role] at hv
  · refine disjoint_of fun v hr ho => ?_
    simp [MGraph.indicator, MGraph.observed] at hr ho
    simp [hr] at ho
  · refine disjoint_of fun v hv ho => ?_
    have role := (m.observed_iff v).mp ho
    simp [MGraph.partiallyObserved, MGraph.latent, role] at hv

omit [DecidableEq A] in
/-- Section 4.2: without always-observed variables, G-MAR gives MCAR,
`R ⊥ (V ∪ U)`. -/
theorem mcar_of_gmar_of_no_observed (m : MGraph n) (law : FiniteLaw (Fin n → A))
    (compatible : Compatible m.graph law.setIndependence) (gmar : m.GMAR)
    (noObserved : ∀ v, m.role v ≠ .observed) :
    law.setIndependence m.indicator (union m.substantive m.latent) empty := by
  have plus := mar_plus_of_gmar m law compatible gmar
  have observedEmpty : m.observed = empty := by
    funext v
    simp [MGraph.observed, empty, noObserved v]
  have substantiveEq : m.substantive = m.partiallyObserved := by
    funext v
    simp [MGraph.substantive, MGraph.observed, noObserved v]
  unfold MARPlus at plus
  rw [observedEmpty] at plus
  rw [substantiveEq]
  exact plus

/-- Proposition 1, item 1, which is Theorem 1, item 2: weak union. -/
theorem mar_star_of_mar_plus (m : MGraph n) (missing : A) (law : FiniteLaw (Fin n → A))
    (plus : MARPlus m law) : MARStar m missing law := by
  intro ω _ _
  let M := missingAt m missing ω
  let C : Mask n := fun v => m.partiallyObserved v && !M v
  have split : union m.partiallyObserved m.latent = union (union M m.latent) C := by
    funext v
    simp only [union, C, M, missingAt]
    cases m.partiallyObserved v <;> cases m.latent v <;> cases decide (ω (m.response v) = missing) <;>
      rfl
  have disj : Disjoint4 m.indicator (union M m.latent) C m.observed := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · refine disjoint_of fun v hr hv => ?_
      have role := (m.indicator_iff v).mp hr
      simp [union, M, missingAt, MGraph.partiallyObserved, MGraph.latent, role] at hv
    · refine disjoint_of fun v hr hv => ?_
      have role := (m.indicator_iff v).mp hr
      simp [C, MGraph.partiallyObserved, role] at hv
    · refine disjoint_of fun v hv hc => ?_
      simp only [C, Bool.and_eq_true, Bool.not_eq_true'] at hc
      simp only [union, Bool.or_eq_true] at hv
      rcases hv with hm | hl
      · simp [hc.2] at hm
      · have role := (m.latent_iff v).mp hl
        simp [MGraph.partiallyObserved, role] at hc
    · refine disjoint_of fun v hr ho => ?_
      have role := (m.indicator_iff v).mp hr
      simp [MGraph.observed, role] at ho
    · refine disjoint_of fun v hv ho => ?_
      have role := (m.observed_iff v).mp ho
      simp [union, M, missingAt, MGraph.partiallyObserved, MGraph.latent, role] at hv
    · refine disjoint_of fun v hc ho => ?_
      have role := (m.observed_iff v).mp ho
      simp [C, MGraph.partiallyObserved, role] at hc
  have weak := (set_independence_semigraphoid law).weak_union disj (split ▸ plus)
  exact weak

/-- Proposition 1, item 3: a possible all-missing pattern gives MAR+. -/
theorem mar_plus_of_all_missing (m : MGraph n) (missing : A) (law : FiniteLaw (Fin n → A))
    (star : MARStar m missing law) (ω : Fin n → A) (present : ω ∈ law.atoms)
    (positive : 0 < law.weight ω)
    (allMissing : ∀ v, m.role v = .partiallyObserved → ω (m.response v) = missing) :
    MARPlus m law := by
  have missingAll : missingAt m missing ω = m.partiallyObserved := by
    funext v
    cases h : m.partiallyObserved v
    · simp [missingAt, h]
    · simp [missingAt, h, allMissing v ((m.partiallyObserved_iff v).mp h)]
  have observedAll : observedGiven m m.partiallyObserved = m.observed := by
    funext v
    simp only [observedGiven]
    cases m.observed v <;> cases m.partiallyObserved v <;> rfl
  have := star ω present positive
  rw [missingAll, observedAll] at this
  exact this

omit [DecidableEq A] in
/-- Theorem 1, item 3(b): with faithfulness MAR+ gives G-MAR. -/
theorem gmar_of_mar_plus (m : MGraph n) (law : FiniteLaw (Fin n → A))
    (faithful : DAGFaithful m.graph law.setIndependence) (plus : MARPlus m law) : m.GMAR := by
  apply (m.gmar_iff_separated).mpr
  apply (faithful _ _ _ ⟨?_, ?_, ?_⟩).mp plus
  · refine disjoint_of fun v hr hv => ?_
    have role := (m.indicator_iff v).mp hr
    simp [union, MGraph.partiallyObserved, MGraph.latent, role] at hv
  · refine disjoint_of fun v hr ho => ?_
    have role := (m.indicator_iff v).mp hr
    simp [MGraph.observed, role] at ho
  · refine disjoint_of fun v hv ho => ?_
    have role := (m.observed_iff v).mp ho
    simp [union, MGraph.partiallyObserved, MGraph.latent, role] at hv

/-- A faithful CI relation is compatible with its DAG. -/
theorem compatible_of_faithful {G : DAG n} {J : Relation n} (faithful : DAGFaithful G J) :
    Compatible G J := fun X Y Z disjoint => (faithful X Y Z disjoint).mpr

/-! ## The generalized intersection rule -/

/-- Intersection for the triples whose last three sets lie in `S`. The
appendix of the paper needs positivity of `P(Y, Z, W)` only. -/
def IntersectionWithin (J : Relation n) (S : Mask n) : Prop :=
  ∀ ⦃X Y W Z : Mask n⦄, Disjoint4 X Y W Z → Subset Y S → Subset W S → Subset Z S →
    J X Y (union Z W) → J X W (union Z Y) → J X (union Y W) Z

theorem intersection_within_of_graphoid {J : Relation n} (g : Graphoid J) (S : Mask n) :
    IntersectionWithin J S := fun _ _ _ _ disjoint _ _ _ => g.intersection disjoint

/-- Lemma 1 of the appendix, from decomposition, intersection and contraction. -/
theorem generalized_intersection {J : Relation n} {S : Mask n} (sg : Semigraphoid J)
    (intersect : IntersectionWithin J S) {X Y W Z T : Mask n}
    (xy : Disjoint X Y) (xw : Disjoint X W) (xz : Disjoint X Z) (xt : Disjoint X T)
    (yw : Disjoint Y W) (yz : Disjoint Y Z) (yt : Disjoint Y T)
    (wz : Disjoint W Z) (wt : Disjoint W T) (zt : Disjoint Z T)
    (yS : Subset Y S) (wS : Subset W S) (zS : Subset Z S)
    (first : J X (union Y T) (union Z W)) (second : J X (union W T) (union Z Y)) :
    J X (union (union Y W) T) Z := by
  have hY : J X Y (union Z W) :=
    sg.decomposition ⟨⟨xy, xt, yt⟩, disjoint_union_right xz xw, disjoint_union_right yz yw,
      disjoint_union_right zt.symm wt.symm⟩ first
  have hW : J X W (union Z Y) :=
    sg.decomposition ⟨⟨xw, xt, wt⟩, disjoint_union_right xz xy, disjoint_union_right wz yw.symm,
      disjoint_union_right zt.symm yt.symm⟩ second
  have hYW : J X (union Y W) Z := intersect ⟨⟨xy, xw, yw⟩, xz, yz, wz⟩ yS wS zS hY hW
  have hYZ : J X Y Z := sg.decomposition ⟨⟨xy, xw, yw⟩, xz, yz, wz⟩ hYW
  have joined := sg.contraction ⟨⟨xy, disjoint_union_right xw xt, disjoint_union_right yw yt⟩, xz, yz,
    disjoint_union_left wz zt.symm⟩ hYZ second
  have reassociate : union Y (union W T) = union (union Y W) T := by
    funext v
    simp [union, Bool.or_assoc]
  rw [reassociate] at joined
  exact joined

/-- The union of a list of masks. -/
def bigUnion (Ms : List (Mask n)) : Mask n := fun v => Ms.any (· v)

private theorem combine (m : MGraph n) {J : Relation n} (sg : Semigraphoid J)
    (intersect : IntersectionWithin J m.substantive) {M B : Mask n}
    (hM : Subset M m.partiallyObserved) (hB : Subset B m.partiallyObserved)
    (first : J m.indicator (union M m.latent) (observedGiven m M))
    (second : J m.indicator (union B m.latent) (observedGiven m B)) :
    J m.indicator (union (union M B) m.latent) (observedGiven m (union M B)) := by
  let Y := diff M B
  let W := diff B M
  let Z := observedGiven m (union M B)
  let T := union (inter M B) m.latent
  have roleOf (v : Fin n) : m.role v = .observed ∨ m.role v = .partiallyObserved ∨
      m.role v = .latent ∨ m.role v = .indicator := by
    cases m.role v <;> simp
  have partialOf {K : Mask n} (hK : Subset K m.partiallyObserved) {v : Fin n} (hv : K v = true) :
      m.role v = .partiallyObserved := (m.partiallyObserved_iff v).mp (hK v hv)
  have firstEq : union Y T = union M m.latent := by
    funext v
    simp only [union, Y, T, diff, inter]
    cases M v <;> cases B v <;> simp
  have firstObs : union Z W = observedGiven m M := by
    funext v
    simp only [union, Z, W, diff, observedGiven]
    cases hb : B v
    · cases M v <;> simp
    · have role := partialOf hB hb
      cases M v <;> simp [MGraph.observed, MGraph.partiallyObserved, role]
  have secondEq : union W T = union B m.latent := by
    funext v
    simp only [union, W, T, diff, inter]
    cases M v <;> cases B v <;> simp
  have secondObs : union Z Y = observedGiven m B := by
    funext v
    simp only [union, Z, Y, diff, observedGiven]
    cases hm : M v
    · cases B v <;> simp
    · have role := partialOf hM hm
      cases B v <;> simp [MGraph.observed, MGraph.partiallyObserved, role]
  have resultEq : union (union Y W) T = union (union M B) m.latent := by
    funext v
    simp only [union, Y, W, T, diff, inter]
    cases M v <;> cases B v <;> simp
  have hR {v : Fin n} (hr : m.indicator v = true) : m.role v = .indicator := (m.indicator_iff v).mp hr
  have hZ {v : Fin n} (hz : Z v = true) : m.role v = .observed ∨
      (m.role v = .partiallyObserved ∧ M v = false ∧ B v = false) := by
    simp only [Z, observedGiven, union, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff] at hz
    rcases hz with ho | ⟨hp, hm, hb⟩
    · exact .inl ((m.observed_iff v).mp ho)
    · exact .inr ⟨(m.partiallyObserved_iff v).mp hp, hm, hb⟩
  have hT {v : Fin n} (ht : T v = true) : (M v = true ∧ B v = true) ∨ m.role v = .latent := by
    simp only [T, union, inter, Bool.or_eq_true, Bool.and_eq_true] at ht
    rcases ht with both | hl
    · exact .inl both
    · exact .inr ((m.latent_iff v).mp hl)
  have xy : Disjoint m.indicator Y := disjoint_of fun v hr hy => by
    have := partialOf hM (Bool.and_eq_true_iff.mp hy).1
    simp [hR hr] at this
  have xw : Disjoint m.indicator W := disjoint_of fun v hr hw => by
    have := partialOf hB (Bool.and_eq_true_iff.mp hw).1
    simp [hR hr] at this
  have xz : Disjoint m.indicator Z := disjoint_of fun v hr hz => by
    rcases hZ hz with h | ⟨h, _⟩ <;> simp [hR hr] at h
  have xt : Disjoint m.indicator T := disjoint_of fun v hr ht => by
    rcases hT ht with ⟨hm, _⟩ | h
    · have := partialOf hM hm
      simp [hR hr] at this
    · simp [hR hr] at h
  have yw : Disjoint Y W := disjoint_of fun v hy hw => by
    simp only [Y, W, diff, Bool.and_eq_true, Bool.not_eq_true'] at hy hw
    simp [hy.1] at hw
  have yz : Disjoint Y Z := disjoint_of fun v hy hz => by
    have hm := (Bool.and_eq_true_iff.mp hy).1
    rcases hZ hz with h | ⟨_, h, _⟩
    · have := partialOf hM hm
      simp [h] at this
    · simp [h] at hm
  have yt : Disjoint Y T := disjoint_of fun v hy ht => by
    simp only [Y, diff, Bool.and_eq_true, Bool.not_eq_true'] at hy
    rcases hT ht with ⟨_, hb⟩ | h
    · simp [hy.2] at hb
    · have := partialOf hM hy.1
      simp [h] at this
  have wz : Disjoint W Z := disjoint_of fun v hw hz => by
    have hb := (Bool.and_eq_true_iff.mp hw).1
    rcases hZ hz with h | ⟨_, _, h⟩
    · have := partialOf hB hb
      simp [h] at this
    · simp [h] at hb
  have wt : Disjoint W T := disjoint_of fun v hw ht => by
    simp only [W, diff, Bool.and_eq_true, Bool.not_eq_true'] at hw
    rcases hT ht with ⟨hm, _⟩ | h
    · simp [hw.2] at hm
    · have := partialOf hB hw.1
      simp [h] at this
  have zt : Disjoint Z T := disjoint_of fun v hz ht => by
    rcases hZ hz with h | ⟨hp, hm, _⟩ <;> rcases hT ht with ⟨hm', _⟩ | h'
    · have := partialOf hM hm'
      simp [h] at this
    · simp [h] at h'
    · simp [hm] at hm'
    · simp [hp] at h'
  have yS : Subset Y m.substantive := fun v hy => by
    simp [MGraph.substantive, hM v (Bool.and_eq_true_iff.mp hy).1]
  have wS : Subset W m.substantive := fun v hw => by
    simp [MGraph.substantive, hB v (Bool.and_eq_true_iff.mp hw).1]
  have zS : Subset Z m.substantive := fun v hz => by
    rcases hZ hz with h | ⟨h, _⟩
    · simp [MGraph.substantive, MGraph.observed, h]
    · simp [MGraph.substantive, MGraph.partiallyObserved, h]
  have result := generalized_intersection sg intersect xy xw xz xt yw yz yt wz wt zt yS wS zS
    (firstEq ▸ firstObs ▸ first) (secondEq ▸ secondObs ▸ second)
  rw [resultEq] at result
  exact result

private theorem big_union_subset {Ms : List (Mask n)} {S : Mask n}
    (sub : ∀ M ∈ Ms, Subset M S) : Subset (bigUnion Ms) S := by
  intro v hv
  obtain ⟨M, mem, inM⟩ := List.any_eq_true.mp hv
  exact sub M mem v inM

private theorem iterated (m : MGraph n) {J : Relation n} (sg : Semigraphoid J)
    (intersect : IntersectionWithin J m.substantive) :
    ∀ (M : Mask n) (Ms : List (Mask n)), (∀ N ∈ M :: Ms, Subset N m.partiallyObserved) →
      (∀ N ∈ M :: Ms, J m.indicator (union N m.latent) (observedGiven m N)) →
      J m.indicator (union (bigUnion (M :: Ms)) m.latent) (observedGiven m (bigUnion (M :: Ms)))
  | M, [], _, ci => by
    have single : bigUnion [M] = M := by
      funext v
      simp [bigUnion]
    rw [single]
    exact ci M (by simp)
  | M, N :: rest, sub, ci => by
    have ih := iterated m sg intersect N rest (fun K hK => sub K (List.mem_cons_of_mem _ hK))
      (fun K hK => ci K (List.mem_cons_of_mem _ hK))
    have split : bigUnion (M :: N :: rest) = union M (bigUnion (N :: rest)) := by
      funext v
      simp [bigUnion, union]
    rw [split]
    exact combine m sg intersect (sub M (by simp))
      (big_union_subset fun K hK => sub K (List.mem_cons_of_mem _ hK)) (ci M (by simp)) ih

private theorem mass_false {Ω : Type} (law : FiniteLaw Ω) : law.mass (fun _ => false) = 0 := by
  unfold FiniteLaw.mass FiniteMass.mass
  induction law.atoms with
  | nil => rfl
  | cons _ rest ih => simpa [Rat.zero_add] using ih

omit [DecidableEq A] in
/-- A distribution without atoms of positive mass satisfies every independence. -/
private theorem set_independence_of_null (law : FiniteLaw (Fin n → A))
    (null : ∀ ω ∈ law.atoms, ¬ 0 < law.weight ω) (X Y Z : Mask n) :
    law.setIndependence X Y Z := by
  classical
  intro c
  apply law.independent_at_zero
  have zero : ∀ ω ∈ law.atoms, law.weight ω = 0 := fun ω mem =>
    Rat.le_antisymm (Rat.not_lt.mp (null ω mem)) (law.nonnegative ω mem)
  rw [← mass_false law]
  exact FiniteMass.mass_congr_on_support _ _ fun ω mem nonzero => absurd (zero ω mem) nonzero

/-- MAR* gives MAR+ when intersection holds on the substantive variables. -/
theorem mar_plus_of_mar_star (m : MGraph n) (missing : A) (law : FiniteLaw (Fin n → A))
    (intersect : IntersectionWithin law.setIndependence m.substantive)
    (somewhere : MissingSomewhere m missing law) (star : MARStar m missing law) :
    MARPlus m law := by
  let positive := law.atoms.filter (fun ω => decide (0 < law.weight ω))
  have positive_iff (ω : Fin n → A) : ω ∈ positive ↔ ω ∈ law.atoms ∧ 0 < law.weight ω := by
    simp [positive]
  cases list : positive with
  | nil =>
    apply set_independence_of_null law
    intro ω mem pos
    have : ω ∈ positive := (positive_iff ω).mpr ⟨mem, pos⟩
    simp [list] at this
  | cons ω rest =>
    have members (N : Mask n) (hN : N ∈ (ω :: rest).map (missingAt m missing)) :
        ∃ ω' ∈ law.atoms, 0 < law.weight ω' ∧ N = missingAt m missing ω' := by
      obtain ⟨ω', mem, rfl⟩ := List.mem_map.mp hN
      obtain ⟨present, pos⟩ := (positive_iff ω').mp (list ▸ mem)
      exact ⟨ω', present, pos, rfl⟩
    have sub (N : Mask n) (hN : N ∈ (ω :: rest).map (missingAt m missing)) :
        Subset N m.partiallyObserved := by
      obtain ⟨_, _, _, rfl⟩ := members N hN
      intro v hv
      exact (Bool.and_eq_true_iff.mp hv).1
    have ci (N : Mask n) (hN : N ∈ (ω :: rest).map (missingAt m missing)) :
        law.setIndependence m.indicator (union N m.latent) (observedGiven m N) := by
      obtain ⟨ω', present, pos, rfl⟩ := members N hN
      exact star ω' present pos
    have result := iterated m (set_independence_semigraphoid law) intersect
      (missingAt m missing ω) (rest.map (missingAt m missing)) sub ci
    have cover : bigUnion (missingAt m missing ω :: rest.map (missingAt m missing)) =
        m.partiallyObserved := by
      funext v
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hv
        exact big_union_subset (fun N hN => sub N hN) v hv
      · intro hv
        obtain ⟨ω', present, pos, missed⟩ := somewhere v ((m.partiallyObserved_iff v).mp hv)
        have mem : ω' ∈ ω :: rest := list ▸ (positive_iff ω').mpr ⟨present, pos⟩
        apply List.any_eq_true.mpr
        refine ⟨missingAt m missing ω', ?_, ?_⟩
        · exact List.mem_map.mpr ⟨ω', mem, rfl⟩
        · simp [missingAt, hv, missed]
    have observedAll : observedGiven m m.partiallyObserved = m.observed := by
      funext v
      simp only [observedGiven]
      cases m.observed v <;> cases m.partiallyObserved v <;> rfl
    rw [cover, observedAll] at result
    exact result

/-! ## Intersection from positivity of the substantive margin -/

section Positivity

private theorem rat_lt_of_lt_of_le {a b c : Rat} (ab : a < b) (bc : b ≤ c) : a < c :=
  Rat.not_le.mp fun ca => Rat.not_le.mpr ab (Rat.le_trans bc ca)

omit [DecidableEq A] in
private theorem restrict_project {S T : Mask n} (sub : Subset S T) (ω : Fin n → A) :
    restrictBlock sub (project T ω) = project S ω := rfl

omit [DecidableEq A] in
private theorem merge_restrictions {S T : Mask n} (value : Block (union S T) A) :
    mergeBlocks (restrictBlock (subset_union_left S T) value)
      (restrictBlock (subset_union_right S T) value) = value := by
  funext v
  unfold mergeBlocks
  split <;> rfl

omit [DecidableEq A] in
private theorem merge_projects (S T : Mask n) (ω : Fin n → A) :
    mergeBlocks (project S ω) (project T ω) = project (union S T) ω :=
  merge_restrictions (project (union S T) ω)

omit [DecidableEq A] in
private theorem restrict_merge_left {S T : Mask n} (s : Block S A) (t : Block T A) :
    restrictBlock (subset_union_left S T) (mergeBlocks s t) = s := by
  funext v
  simp [restrictBlock, mergeBlocks, v.property]

omit [DecidableEq A] in
private theorem restrict_merge_right {S T : Mask n} (disj : Disjoint S T)
    (s : Block S A) (t : Block T A) :
    restrictBlock (subset_union_right S T) (mergeBlocks s t) = t := by
  funext v
  simp [restrictBlock, mergeBlocks, disj.symm v.val v.property]

omit [DecidableEq A] in
private theorem given_pair_of_union {D E : Type} (law : FiniteLaw (Fin n → A))
    (x : (Fin n → A) → D) (y : (Fin n → A) → E) (S T : Mask n) (disj : Disjoint S T) :
    open Classical in
    law.IndependentGiven x y (project (union S T)) ↔
      law.IndependentGiven x y (fun ω => (project S ω, project T ω)) := by
  classical
  have eventEq (s : Block S A) (t : Block T A) :
      valueEvent (project (union S T)) (mergeBlocks s t) =
        valueEvent (fun ω => (project S ω, project T ω)) (s, t) := by
    funext ω
    apply Bool.eq_iff_iff.mpr
    simp only [valueEvent, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have hS := congrArg (restrictBlock (subset_union_left S T)) h
        simpa only [restrict_project, restrict_merge_left] using hS
      · have hT := congrArg (restrictBlock (subset_union_right S T)) h
        simpa only [restrict_project, restrict_merge_right disj] using hT
    · rintro ⟨hS, hT⟩
      rw [← hS, ← hT, merge_projects]
  constructor
  · intro h c
    rcases c with ⟨s, t⟩
    change law.IndependentAt x y (valueEvent (fun ω => (project S ω, project T ω)) (s, t))
    rw [← eventEq]
    exact h _
  · intro h c
    have new := h (restrictBlock (subset_union_left S T) c, restrictBlock (subset_union_right S T) c)
    change law.IndependentAt x y (valueEvent _ _) at new
    rw [← eventEq, merge_restrictions] at new
    exact new

omit [DecidableEq A] in
private theorem given_pair_on_right {D : Type} (law : FiniteLaw (Fin n → A))
    (x : (Fin n → A) → D) (S T Z : Mask n) :
    open Classical in
    law.IndependentGiven x (project (union S T)) (project Z) ↔
      law.IndependentGiven x (fun ω => (project S ω, project T ω)) (project Z) := by
  classical
  constructor
  · intro h
    exact h.map_right fun c => (restrictBlock (subset_union_left S T) c,
      restrictBlock (subset_union_right S T) c)
  · intro h
    have mapped := h.map_right fun p => mergeBlocks p.1 p.2
    simpa only [Function.comp_def, merge_projects] using mapped

/-- The intersection rule for disjoint masks needs positivity of the margin
of the last three blocks only. -/
theorem set_independence_intersection (law : FiniteLaw (Fin n → A)) (default : A)
    {X Y W Z : Mask n} (disj : Disjoint4 X Y W Z)
    (support : ∀ a : Fin n → A, 0 < law.mass (stratum (union Z (union Y W)) a))
    (first : law.setIndependence X Y (union Z W)) (second : law.setIndependence X W (union Z Y)) :
    law.setIndependence X (union Y W) Z := by
  classical
  have firstPair := (given_pair_of_union law (project X) (project Y) Z W disj.2.2.2.symm).mp first
  have secondPair := (given_pair_of_union law (project X) (project W) Z Y disj.2.2.1.symm).mp second
  apply (given_pair_on_right law (project X) Y W Z).mpr
  apply firstPair.intersection secondPair
  intro z _ y w
  let ω : Fin n → A := fun v =>
    if hz : Z v = true then z ⟨v, hz⟩
    else if hy : Y v = true then y ⟨v, hy⟩
    else if hw : W v = true then w ⟨v, hw⟩
    else default
  have zEq : project Z ω = z := by
    funext v
    simp [project, ω, v.property]
  have yEq : project Y ω = y := by
    funext v
    simp [project, ω, disj.2.2.1 v.val v.property, v.property]
  have wEq : project W ω = w := by
    funext v
    simp [project, ω, disj.2.2.2 v.val v.property, disj.1.2.2.symm v.val v.property,
      v.property]
  apply Rat.ne_of_gt
  apply rat_lt_of_lt_of_le (support ω)
  apply law.mass_mono
  intro a _ agrees
  have same : ∀ v, (union Z (union Y W)) v = true → a v = ω v := by
    intro v hv
    have all := List.all_eq_true.mp agrees v (List.mem_finRange v)
    simpa [hv] using all
  have onZ : project Z a = project Z ω := by
    funext v
    exact same v.val (by simp [union, v.property])
  have onY : project Y a = project Y ω := by
    funext v
    exact same v.val (by simp [union, v.property])
  have onW : project W a = project W ω := by
    funext v
    exact same v.val (by simp [union, v.property])
  simp [andEvent, valueEvent, onZ, onY, onW, zEq, yEq, wEq]

/-- Strict positivity of `P(V)` gives intersection on substantive triples. -/
theorem intersection_within_of_positive (m : MGraph n) (law : FiniteLaw (Fin n → A))
    (default : A) (positive : SubstantivePositive m law) :
    IntersectionWithin law.setIndependence m.substantive := by
  intro X Y W Z disj yS wS zS first second
  apply set_independence_intersection law default disj _ first second
  intro a
  apply rat_lt_of_lt_of_le (positive a)
  apply law.mass_mono
  intro b _ agrees
  apply List.all_eq_true.mpr
  intro v _
  have all := List.all_eq_true.mp agrees v (List.mem_finRange v)
  simp only [decide_eq_true_eq] at all ⊢
  intro inside
  apply all
  simp only [union, Bool.or_eq_true] at inside
  rcases inside with hz | hy | hw
  · exact zS v hz
  · exact yS v hy
  · exact wS v hw

end Positivity

/-- Proposition 1, item 2: with a strictly positive substantive margin,
MAR* gives MAR+. -/
theorem mar_plus_of_mar_star_positive (m : MGraph n) (missing : A) (law : FiniteLaw (Fin n → A))
    (positive : SubstantivePositive m law) (somewhere : MissingSomewhere m missing law)
    (star : MARStar m missing law) : MARPlus m law :=
  mar_plus_of_mar_star m missing law (intersection_within_of_positive m law missing positive)
    somewhere star

/-- Theorem 1, item 3(a): with faithfulness, MAR* gives MAR+. -/
theorem mar_plus_of_mar_star_faithful (m : MGraph n) (missing : A) (law : FiniteLaw (Fin n → A))
    (faithful : DAGFaithful m.graph law.setIndependence) (somewhere : MissingSomewhere m missing law)
    (star : MARStar m missing law) : MARPlus m law :=
  mar_plus_of_mar_star m missing law
    (intersection_within_of_graphoid (faithful_graphoid faithful (set_independence_semigraphoid law)) _)
    somewhere star

/-- Theorem 1, item 3: under faithfulness the three conditions agree. -/
theorem gmar_mar_plus_mar_star_of_faithful (m : MGraph n) (missing : A)
    (law : FiniteLaw (Fin n → A)) (faithful : DAGFaithful m.graph law.setIndependence)
    (somewhere : MissingSomewhere m missing law) :
    (m.GMAR ↔ MARPlus m law) ∧ (MARPlus m law ↔ MARStar m missing law) :=
  ⟨⟨mar_plus_of_gmar m law (compatible_of_faithful faithful), gmar_of_mar_plus m law faithful⟩,
    ⟨mar_star_of_mar_plus m missing law, mar_plus_of_mar_star_faithful m missing law faithful somewhere⟩⟩

end

end OpenCausalScience.Papers.Tian2015.VariableLevelMAR
