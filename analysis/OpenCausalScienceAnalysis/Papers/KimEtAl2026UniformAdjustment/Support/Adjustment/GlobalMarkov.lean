import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.CondMI
import OpenCausalScience.Discovery.OrderedMarkov

/-!
# Conditional independence of random variables is a semigraphoid; the global Markov property

For random variables `X i : Ω → E i` indexed by the vertices `Fin n` of a DAG, with standard
Borel state spaces, `ZeroInfo P X A B C` says that the coordinates in `A` and in `B` have zero
conditional mutual information given those in `C` (`Mec.CommonOpt.condMI`, ported from the
common-optimal-adjustment paper).  On a standard Borel sample space this is Mathlib's
`CondIndepFun` of the coordinate tuples (`zeroInfo_iff_condIndepFun`).

* `zeroInfo_semigraphoid`: the relation is a semigraphoid in the sense of the public
  `OpenCausalScience.Probability.CI.Semigraphoid` (symmetry, decomposition, weak union,
  contraction), from the chain rule and nonnegativity of conditional mutual information.
* `global_markov`: the ordered local Markov property for a DAG gives conditional independence
  for every d-separation, by the public `OpenCausalScience.Discovery.OrderedLocalMarkov.
  global_independence` (OpenCausalScience `2418741`), which is imported, not re-proved.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Adjustment.GlobalMarkov

open OpenCausalScience
open OpenCausalScience.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {E : Fin n → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]

/-- The coordinates of the vertices in a mask. -/
abbrev Coords (E : Fin n → Type*) (A : CI.Mask n) := (i : {i : Fin n // A i = true}) → E i

/-- The tuple of the random variables of the vertices in `A`. -/
def tuple (X : ∀ i, Ω → E i) (A : CI.Mask n) (ω : Ω) : Coords E A := fun i => X i.1 ω

theorem measurable_tuple {X : ∀ i, Ω → E i} (hX : ∀ i, Measurable (X i)) (A : CI.Mask n) :
    Measurable (tuple X A) :=
  Measurable.of_eval (fun i => hX i.1)

/-- Coordinates of a union, split into the two parts. -/
def splitUnion (A B : CI.Mask n) (x : Coords E (CI.union A B)) : Coords E A × Coords E B :=
  (fun i => x ⟨i.1, by simp [CI.union, i.2]⟩, fun i => x ⟨i.1, by simp [CI.union, i.2]⟩)

theorem member_right_of_union {A B : CI.Mask n} {v : Fin n} (h : CI.union A B v = true)
    (notA : ¬ A v = true) : B v = true := by
  simp only [CI.union, Bool.or_eq_true] at h
  exact h.resolve_left notA

/-- Coordinates of two masks, joined on their union (the first mask wins on overlaps). -/
def joinUnion (A B : CI.Mask n) (p : Coords E A × Coords E B) : Coords E (CI.union A B) :=
  fun i => if h : A i.1 = true then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, member_right_of_union i.2 h⟩

theorem measurable_splitUnion (A B : CI.Mask n) : Measurable (splitUnion (E := E) A B) :=
  (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem joinUnion_left {A B : CI.Mask n} (p : Coords E A × Coords E B)
    (i : {i : Fin n // CI.union A B i = true}) (h : A i.1 = true) :
    joinUnion A B p i = p.1 ⟨i.1, h⟩ :=
  dite_cond_eq_true (eq_true h)

theorem joinUnion_right {A B : CI.Mask n} (p : Coords E A × Coords E B)
    (i : {i : Fin n // CI.union A B i = true}) (h : ¬ A i.1 = true) :
    joinUnion A B p i = p.2 ⟨i.1, member_right_of_union i.2 h⟩ :=
  dite_cond_eq_false (eq_false h)

theorem measurable_joinUnion (A B : CI.Mask n) : Measurable (joinUnion (E := E) A B) := by
  refine Measurable.of_eval (fun i => ?_)
  by_cases h : A i.1 = true
  · have e : (fun p : Coords E A × Coords E B => joinUnion A B p i) =
        fun p => p.1 ⟨i.1, h⟩ := funext fun p => joinUnion_left p i h
    rw [e]
    exact (measurable_pi_apply _).comp measurable_fst
  · have e : (fun p : Coords E A × Coords E B => joinUnion A B p i) =
        fun p => p.2 ⟨i.1, member_right_of_union i.2 h⟩ := funext fun p => joinUnion_right p i h
    rw [e]
    exact (measurable_pi_apply _).comp measurable_snd

theorem tuple_union (X : ∀ i, Ω → E i) (A B : CI.Mask n) (ω : Ω) :
    tuple X (CI.union A B) ω = joinUnion A B (tuple X A ω, tuple X B ω) := by
  funext i
  by_cases h : A i.1 = true
  · rw [joinUnion_left _ i h]
    rfl
  · rw [joinUnion_right _ i h]
    rfl

theorem tuple_split (X : ∀ i, Ω → E i) (A B : CI.Mask n) (ω : Ω) :
    (tuple X A ω, tuple X B ω) = splitUnion A B (tuple X (CI.union A B) ω) := rfl

variable (P : Measure Ω) [IsFiniteMeasure P] {X : ∀ i, Ω → E i}

open Mec.CommonOpt

/-- Conditional independence of the coordinates in `A` and in `B` given those in `C`, as
vanishing conditional mutual information. -/
noncomputable def ZeroInfo (X : ∀ i, Ω → E i) : CI.Relation n :=
  fun A B C => condMI P (tuple X A) (tuple X B) (tuple X C) = 0

/-- The union of two masks in the first argument is the pair of their tuples. -/
theorem condMI_union_left {β γ : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (hX : ∀ i, Measurable (X i)) (A B : CI.Mask n) {Y : Ω → β} {Z : Ω → γ}
    (hY : Measurable Y) (hZ : Measurable Z) :
    condMI P (tuple X (CI.union A B)) Y Z = condMI P (fun ω => (tuple X A ω, tuple X B ω)) Y Z :=
  condMI_congr_left P ((measurable_tuple hX A).prodMk (measurable_tuple hX B))
    (measurable_tuple hX _) hY hZ (measurable_joinUnion A B) (measurable_splitUnion A B)
    (tuple_union X A B) (tuple_split X A B)

/-- The union of two masks in the conditioning argument is the pair of their tuples. -/
theorem condMI_union_cond {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] (hX : ∀ i, Measurable (X i))
    (A B : CI.Mask n) {U : Ω → α} {Y : Ω → β} (hU : Measurable U) (hY : Measurable Y) :
    condMI P U Y (tuple X (CI.union A B)) = condMI P U Y (fun ω => (tuple X A ω, tuple X B ω)) :=
  condMI_congr_cond P hU hY ((measurable_tuple hX A).prodMk (measurable_tuple hX B))
    (measurable_tuple hX _) (measurable_joinUnion A B) (measurable_splitUnion A B)
    (tuple_union X A B) (tuple_split X A B)

/-- Exchanging the components of a pair in the first argument. -/
theorem condMI_swap_left {α α' β γ : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α'] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ] {U : Ω → α} {U' : Ω → α'}
    {Y : Ω → β} {Z : Ω → γ} (hU : Measurable U) (hU' : Measurable U') (hY : Measurable Y)
    (hZ : Measurable Z) :
    condMI P (fun ω => (U ω, U' ω)) Y Z = condMI P (fun ω => (U' ω, U ω)) Y Z :=
  condMI_congr_left P (hU'.prodMk hU) (hU.prodMk hU') hY hZ measurable_swap measurable_swap
    (fun _ => rfl) (fun _ => rfl)

theorem zero_of_add_left {a b : ℝ≥0∞} (h : a + b = 0) : a = 0 := by
  simp at h
  exact h.1

theorem zero_of_add_right {a b : ℝ≥0∞} (h : a + b = 0) : b = 0 := by
  simp at h
  exact h.2

/-- **The zero-information relation is a semigraphoid.** -/
theorem zeroInfo_semigraphoid [StandardBorelSpace Ω] (hX : ∀ i, Measurable (X i)) :
    CI.Semigraphoid (ZeroInfo P X) := by
  have mT := measurable_tuple hX
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the empty mask carries no information
    intro A C
    show condMI P (tuple X A) (tuple X CI.empty) (tuple X C) = 0
    rw [condMI_symm P (mT A) (mT CI.empty) (mT C)]
    have none : ∀ i : {i : Fin n // CI.empty i = true}, False := fun i => by
      have h := i.2
      simp [CI.empty] at h
    exact condMI_eq_zero_of_comp P (mT A) (mT C)
      (f := fun _ => fun i => (none i).elim) measurable_const
      (fun _ => funext fun i => (none i).elim)
  · -- symmetry
    intro A B C h
    show condMI P (tuple X B) (tuple X A) (tuple X C) = 0
    rw [condMI_symm P (mT B) (mT A) (mT C)]
    exact h
  · -- decomposition
    intro A B W C _ h
    show condMI P (tuple X A) (tuple X B) (tuple X C) = 0
    change condMI P (tuple X A) (tuple X (CI.union B W)) (tuple X C) = 0 at h
    rw [condMI_symm P (mT A) (mT (CI.union B W)) (mT C), condMI_union_left P hX B W (mT A) (mT C),
      condMI_chain P (mT B) (mT W) (mT A) (mT C)] at h
    rw [condMI_symm P (mT A) (mT B) (mT C)]
    exact zero_of_add_left h
  · -- weak union
    intro A B W C _ h
    show condMI P (tuple X A) (tuple X B) (tuple X (CI.union C W)) = 0
    change condMI P (tuple X A) (tuple X (CI.union B W)) (tuple X C) = 0 at h
    rw [condMI_symm P (mT A) (mT (CI.union B W)) (mT C), condMI_union_left P hX B W (mT A) (mT C),
      condMI_swap_left P (mT B) (mT W) (mT A) (mT C),
      condMI_chain P (mT W) (mT B) (mT A) (mT C)] at h
    rw [condMI_symm P (mT A) (mT B) (mT (CI.union C W)),
      condMI_union_cond P hX C W (mT B) (mT A)]
    exact zero_of_add_right h
  · -- contraction
    intro A B W C _ h₁ h₂
    show condMI P (tuple X A) (tuple X (CI.union B W)) (tuple X C) = 0
    change condMI P (tuple X A) (tuple X B) (tuple X C) = 0 at h₁
    change condMI P (tuple X A) (tuple X W) (tuple X (CI.union C B)) = 0 at h₂
    rw [condMI_symm P (mT A) (mT B) (mT C)] at h₁
    rw [condMI_symm P (mT A) (mT W) (mT (CI.union C B)),
      condMI_union_cond P hX C B (mT W) (mT A)] at h₂
    rw [condMI_symm P (mT A) (mT (CI.union B W)) (mT C), condMI_union_left P hX B W (mT A) (mT C),
      condMI_chain P (mT B) (mT W) (mT A) (mT C), h₁, h₂, add_zero]

/-- On a standard Borel sample space, zero information is Mathlib's conditional independence of
the coordinate tuples. -/
theorem zeroInfo_iff_condIndepFun [StandardBorelSpace Ω] (hX : ∀ i, Measurable (X i))
    (A B C : CI.Mask n) :
    ZeroInfo P X A B C ↔
      CondIndepFun (MeasurableSpace.comap (tuple X C) inferInstance)
        (measurable_tuple hX C).comap_le (tuple X A) (tuple X B) P :=
  condMI_eq_zero_iff P (measurable_tuple hX A) (measurable_tuple hX B) (measurable_tuple hX C)

/-- **Global Markov property.**  If the random variables satisfy the ordered local Markov
property of a DAG (with distinct ranks), every d-separation `A ⊥ B | C` gives conditional
independence of the coordinate tuples. -/
theorem global_markov [StandardBorelSpace Ω] (hX : ∀ i, Measurable (X i)) (G : DAG n)
    (localMarkov : Discovery.OrderedLocalMarkov G G.rank (ZeroInfo P X))
    (distinctRank : ∀ u v, G.rank u = G.rank v → u = v)
    (Q : Moralization.Query G) (leftOutside : CI.Disjoint Q.left Q.condition.member)
    (rightOutside : CI.Disjoint Q.right Q.condition.member) (separated : ¬ Q.DConnection) :
    CondIndepFun (MeasurableSpace.comap (tuple X Q.condition.member) inferInstance)
      (measurable_tuple hX _).comap_le (tuple X Q.left) (tuple X Q.right) P :=
  (zeroInfo_iff_condIndepFun P hX _ _ _).mp
    (Discovery.OrderedLocalMarkov.global_independence (zeroInfo_semigraphoid P hX) localMarkov
      distinctRank Q leftOutside rightOutside separated)

end Adjustment.GlobalMarkov
