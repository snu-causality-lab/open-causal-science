import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteObservableMoments

/-! The independence of exogenous blocks gives the product relation for
moments of arbitrary local observables in finite weighted SCMs. -/

namespace CtfLean.FiniteObservableIndependence

open FiniteExogenous KernelSemantics KernelFactorization KernelRowMoments
open WorldTerms CombinatorialCumulants CompleteMomentLabels EvidenceMixedMoments
open scoped BigOperators

variable {State : Type} [Fintype State]

noncomputable def atomExpectation (law : FiniteLaw State ℝ)
    (observable : State → ℝ) : ℝ :=
  ∑ state, mass law (fun other => other = state) * observable state

theorem atomExpectation_fibers {Target : Type} (law : FiniteLaw State ℝ)
    (image : State → Target) (values : Finset Target) (covers : ∀ state, image state ∈ values)
    (observable : Target → ℝ) :
    atomExpectation law (fun state => observable (image state)) =
      ∑ value ∈ values, mass law (fun state => image state = value) * observable value := by
  classical
  have individual (value : Target) :
      mass law (fun state => image state = value) * observable value =
        ∑ state, mass law (fun other => other = state) *
          (if image state = value then observable value else 0) := by
    rw [event_mass_as_atom_sum law (fun state => image state = value), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro state _
    by_cases same : image state = value
    · simp only [ite_eq_left same, mul_one]
    · simp only [ite_eq_right same, mul_zero, zero_mul]
  simp only [individual]
  rw [Finset.sum_comm]
  unfold atomExpectation
  apply Finset.sum_congr rfl
  intro state _
  rw [← Finset.mul_sum, Finset.sum_ite_eq values, ite_eq_left (covers state)]

theorem atomExpectation_mul_of_independent (law : FiniteLaw State ℝ)
    (left right : State → ℝ) (independent : Independent (mass law) left right) :
    atomExpectation law (fun s => left s * right s) =
      atomExpectation law left * atomExpectation law right := by
  classical
  let leftImage := Finset.univ.image left
  let rightImage := Finset.univ.image right
  have leftCovers (s : State) : left s ∈ leftImage := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have rightCovers (s : State) : right s ∈ rightImage := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have productCovers (s : State) : (left s, right s) ∈ leftImage ×ˢ rightImage :=
    Finset.mem_product.mpr ⟨leftCovers s, rightCovers s⟩
  calc
    _ = ∑ value ∈ leftImage ×ˢ rightImage,
        mass law (fun s => (left s, right s) = value) * (value.1 * value.2) :=
      atomExpectation_fibers law (fun s => (left s, right s)) _ productCovers (fun value => value.1 * value.2)
    _ = ∑ a ∈ leftImage, ∑ b ∈ rightImage,
        (mass law (fun s => left s = a) * a) * (mass law (fun s => right s = b) * b) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      have massPair : mass law (fun s => (left s, right s) = (a, b)) =
          mass law (fun s => left s = a ∧ right s = b) := by
        apply congrArg (mass law)
        funext s
        apply propext
        constructor
        · intro h
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · rintro ⟨h₁, h₂⟩
          exact Prod.ext h₁ h₂
      rw [massPair, independent (fun x => x = a) (fun y => y = b)]
      ring
    _ = _ := by
      have leftEval := atomExpectation_fibers law left leftImage leftCovers id
      have rightEval := atomExpectation_fibers law right rightImage rightCovers id
      change atomExpectation law left = _ at leftEval
      change atomExpectation law right = _ at rightEval
      rw [leftEval, rightEval]
      simp only [id_eq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

variable {V : Type} [DecidableEq V]
variable {Value Basis : V → Type} {graph : Graph V} {bidirected : V → V → Prop}

omit [DecidableEq V] in
private theorem path_transitive {active : Finset V} {x y z : V}
    (fromX : PathIn bidirected active x y) (fromY : PathIn bidirected active y z) :
    PathIn bidirected active x z := by
  induction fromY with
  | stay => exact fromX
  | forward e _ ih => exact .forward e ih
  | backward e _ ih => exact .backward e ih

omit [DecidableEq V] in
private theorem path_reverse {active : Finset V} {x y : V}
    (path : PathIn bidirected active x y) : PathIn bidirected active y x := by
  induction path with
  | stay => exact .stay
  | forward e _ ih => exact path_transitive (.backward e .stay) ih
  | backward e _ ih => exact path_transitive (.forward e .stay) ih

/-- Every nonempty disconnected block can be partitioned into two nonempty,
nonadjacent sets. Reachability uses either orientation of each bidirected edge. -/
theorem nonadjacent_split_of_disconnected (active : Finset V) (nonempty : active.Nonempty)
    (disconnected : ¬ Connected bidirected active) :
    ∃ left right : Finset V, left.Nonempty ∧ right.Nonempty ∧ left ∪ right = active ∧
      Nonadjacent bidirected (fun v => v ∈ left) (fun v => v ∈ right) := by
  classical
  obtain ⟨root, inActive⟩ := nonempty
  let left := active.filter (PathIn bidirected active root)
  let right := active \ left
  have rootInLeft : root ∈ left := Finset.mem_filter.mpr ⟨inActive, .stay⟩
  have included : left ⊆ active := Finset.filter_subset _ _
  have rightNonempty : right.Nonempty := by
    by_contra empty
    apply disconnected
    have allReach (v : V) (belongs : v ∈ active) : PathIn bidirected active root v := by
      have inLeft : v ∈ left := by
        by_contra notInLeft
        exact empty ⟨v, Finset.mem_sdiff.mpr ⟨belongs, notInLeft⟩⟩
      exact (Finset.mem_filter.mp inLeft).2
    exact ⟨⟨root, inActive⟩, fun x y hx hy =>
      path_transitive (path_reverse (allReach x hx)) (allReach y hy)⟩
  have union : left ∪ right = active := by
    ext v
    simp only [right, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact included h
      · exact h
    · intro h
      by_cases belongs : v ∈ left
      · exact Or.inl belongs
      · exact Or.inr ⟨h, belongs⟩
  refine ⟨left, right, ⟨root, rootInLeft⟩, rightNonempty, union, ?_⟩
  constructor
  · intro v hv same
    exact (Finset.mem_sdiff.mp same).2 hv
  · intro x y hx hy
    have xParts := Finset.mem_filter.mp hx
    obtain ⟨yHere, yNotLeft⟩ := Finset.mem_sdiff.mp hy
    have diff : x ≠ y := fun same => yNotLeft (same ▸ hx)
    constructor
    · intro forward
      apply yNotLeft
      exact Finset.mem_filter.mpr ⟨yHere, .forward ⟨(x, y), xParts.1, yHere, diff, forward⟩ xParts.2⟩
    · intro backward
      apply yNotLeft
      exact Finset.mem_filter.mpr ⟨yHere, .backward ⟨(y, x), yHere, xParts.1, diff.symm, backward⟩ xParts.2⟩

/-- Actual SCM response-table moments obey the product formula on any
nonadjacent split, including a side with no retained sites. -/
theorem centeredMoment_split_nonadjacent (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
    [Fintype m.State] (observable : ∀ v, Basis v → ResponseTable Value graph v → ℝ)
    (left right active : Finset V) (union : left ∪ right = active)
    (apart : Nonadjacent bidirected (fun v => v ∈ left) (fun v => v ∈ right))
    (requested : (v : ↥active) → Basis v.val) :
    centeredMoment bidirected m observable active requested =
      centeredMoment bidirected m observable left
        (restrictIndices requested (union ▸ Finset.subset_union_left)) *
      centeredMoment bidirected m observable right
        (restrictIndices requested (union ▸ Finset.subset_union_right)) := by
  classical
  have disjoint : Disjoint left right :=
    Finset.disjoint_left.mpr apart.1
  let lSub : left ⊆ active := union ▸ Finset.subset_union_left
  let rSub : right ⊆ active := union ▸ Finset.subset_union_right
  let leftPart (state : m.State) :=
    ∏ v : ↥left, observable v.val (requested ⟨v.val, lSub v.property⟩)
      (responseState m.mechanism.toModel state v.val)
  let rightPart (state : m.State) :=
    ∏ v : ↥right, observable v.val (requested ⟨v.val, rSub v.property⟩)
      (responseState m.mechanism.toModel state v.val)
  have independent : Independent (mass m.law) leftPart rightPart :=
    (m.independent (fun v => v ∈ left) (fun v => v ∈ right) apart).map
      (fun coordinates => ∏ v : ↥left, observable v.val (requested ⟨v.val, lSub v.property⟩)
        (m.mechanism.mechanism v.val (coordinates v)))
      (fun coordinates => ∏ v : ↥right, observable v.val (requested ⟨v.val, rSub v.property⟩)
        (m.mechanism.mechanism v.val (coordinates v)))
  change (∑ s, mass m.law (fun other => other = s) *
      ∏ v : ↥active, observable v.val (requested v) (responseState m.mechanism.toModel s v.val)) =
    atomExpectation m.law leftPart * atomExpectation m.law rightPart
  rw [← atomExpectation_mul_of_independent _ _ _ independent]
  unfold atomExpectation
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  let fullTerm (v : V) := if isMember : v ∈ active then
    observable v (requested ⟨v, isMember⟩) (responseState m.mechanism.toModel state v) else 1
  have restrictProduct (block : Finset V) (inside : block ⊆ active) :
      (∏ v : ↥block, observable v.val (requested ⟨v.val, inside v.property⟩)
        (responseState m.mechanism.toModel state v.val)) = ∏ v ∈ block, fullTerm v := by
    rw [← Finset.prod_attach block fullTerm]
    apply Finset.prod_congr rfl
    intro v _
    simp only [fullTerm, dite_eq_left (inside v.property)]
  change _ = leftPart state * rightPart state
  rw [restrictProduct active Finset.Subset.rfl]
  change (∏ v ∈ active, fullTerm v) =
    (∏ v : ↥left, observable v.val (requested ⟨v.val, lSub v.property⟩)
      (responseState m.mechanism.toModel state v.val)) *
      ∏ v : ↥right, observable v.val (requested ⟨v.val, rSub v.property⟩)
        (responseState m.mechanism.toModel state v.val)
  rw [restrictProduct left lSub, restrictProduct right rSub, ← Finset.prod_union disjoint, union]

#print axioms atomExpectation_mul_of_independent
#print axioms nonadjacent_split_of_disconnected
#print axioms centeredMoment_split_nonadjacent

end CtfLean.FiniteObservableIndependence
