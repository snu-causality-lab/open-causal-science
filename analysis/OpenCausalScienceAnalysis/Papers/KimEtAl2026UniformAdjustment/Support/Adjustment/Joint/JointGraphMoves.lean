import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointOutcomeBoundary

/-! The three graphical comparison moves for joint treatment. -/

namespace NPAdjustment.JointGraphMoves

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation CtfLean.MActiveWalks
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary

variable {V : Type}

def apart (g : Diagram V) (sources targets selected : V → Prop) : Prop :=
  ∀ q, targets q → separated g sources q selected

def added (g : Diagram V) (sources candidate selected : V → Prop) (q : V) : Prop :=
  candidate q ∧ ¬ selected q ∧ separated g sources q selected

def enlarged (g : Diagram V) (sources candidate selected : V → Prop) : V → Prop :=
  Union selected (added g sources candidate selected)

def shared (g : Diagram V) (sources candidate selected : V → Prop) (q : V) : Prop :=
  candidate q ∧ enlarged g sources candidate selected q

def removed (candidate selected : V → Prop) (q : V) : Prop :=
  selected q ∧ ¬ candidate q

theorem partition {g : Diagram V} {A O Z : V → Prop} :
    Union (shared g A O Z) (removed O Z) = enlarged g A O Z := by
  funext q
  apply propext
  constructor
  · rintro (shared | outside)
    · exact shared.2
    · exact .inl outside.1
  · intro enlarged
    by_cases inside : O q
    · exact .inl ⟨inside, enlarged⟩
    · rcases enlarged with original | add
      · exact .inr ⟨original, inside⟩
      · exact (inside add.1).elim

/-- A set of variables separated from all treatments given a valid set
can be added simultaneously. -/
theorem valid_enlarged {g : Diagram V} {A O Z : V → Prop} {y : V}
    (yRoot : roots g A y y) (permitted : Subset O (allowed g A y))
    (hZ : valid g A y Z) :
    valid g A y (enlarged (properBackdoor g A y) A O Z) := by
  let h := properBackdoor g A y
  let add := added h A O Z
  have addAllowed : Subset add (allowed g A y) := fun {_} h => permitted h.1
  have addNotY : ¬ add y := fun h => root_outside_allowed yRoot (addAllowed h)
  have zNotY : ¬ Z y := fun hz => root_outside_allowed yRoot (hZ.1 hz)
  refine ⟨fun {_} h => h.elim (fun original => hZ.1 original) (fun addition => addAllowed addition), ?_⟩
  intro a ha
  let targets := Union add (One y)
  have separatedTargets : SetSeparated h a targets Z := by
    intro v hit
    rcases hit with added | eq
    · exact added.2.2 a ha
    · change v = y at eq
      rw [eq]
      exact hZ.2 a ha
  have sourceOutside : ¬ targets a := by
    rintro (added | eq)
    · exact source_outside_allowed ha (addAllowed added)
    · exact root_outside_sources yRoot (eq ▸ ha)
  have conditionDisjoint : ∀ v, targets v → ¬ Z v := by
    intro v hv
    rcases hv with added | eq
    · exact added.2.1
    · exact eq.symm ▸ zNotY
  have sep' := graphical_weak_union sourceOutside conditionDisjoint separatedTargets
    (show targets y from .inr rfl)
  have same : CutOne (Union Z targets) y = enlarged h A O Z := by
    funext v
    apply propext
    constructor
    · rintro ⟨original | addV | eq, neq⟩
      · exact .inl original
      · exact .inr addV
      · exact (neq eq).elim
    · rintro (original | addV)
      · exact ⟨.inl original, fun eq => zNotY (eq ▸ original)⟩
      · exact ⟨.inr (.inl addV), fun eq => addNotY (eq ▸ addV)⟩
  rwa [same] at sep'

private theorem reach_stays_in_closure {g : Diagram V} {within selected : V → Prop}
    {x y : V} (hx : within x) (route : Reach (avoiding (augment g within) selected) x y) : within y := by
  induction route with
  | refl => exact hx
  | step _ direction _ =>
    exact direction.elim (fun edge => edge.2.2.2.1) (fun edge => edge.2.2.1)

/-- Membership in the outcome component of the common ancestor graph gives
separation from the entire treatment set. -/
theorem outcome_side_separated {g : Diagram V} {A Z : V → Prop} {y q : V}
    (different : ¬ A y) (yRoot : roots g A y y) (hZ : valid g A y Z)
    (qAllowed : allowed g A y q) (qNotZ : ¬ Z q)
    (route : let h := properBackdoor g A y
      Reach (avoiding (augment h (closure h A y Z)) Z) y q) :
    separated (properBackdoor g A y) A q Z := by
  let h := properBackdoor g A y
  have sourceOutside : ∀ a, A a → ¬ Z a :=
    fun a ha hz => source_outside_allowed ha (hZ.1 hz)
  have yNotZ : ¬ Z y := fun hz => root_outside_allowed yRoot (hZ.1 hz)
  have noReachY := (separated_iff_no_augmented_reach h A Z y different yNotZ sourceOutside).mp hZ.2
  have qWithin : closure h A y Z q :=
    reach_stays_in_closure ⟨y, .inr (.inl rfl), .refl _⟩ route
  apply (separated_iff_no_augmented_reach h A Z q
    (fun ha => source_outside_allowed ha qAllowed) qNotZ sourceOutside).mpr
  intro a ha connect
  have closureSubset : Subset (closure h A q Z) (closure h A y Z) := by
    rintro v ⟨u, seed | seed | seed, toward⟩
    · exact ⟨u, .inl seed, toward⟩
    · subst u
      exact closure_ancestor_closed toward qWithin
    · exact ⟨u, .inr (.inr seed), toward⟩
  have larger : Reach (avoiding (augment h (closure h A y Z)) Z) a q := by
    apply Reach.inclusion _ connect
    rintro p t ⟨hp, ht, adjacent⟩
    exact ⟨hp, ht, augment_mono closureSubset adjacent⟩
  exact noReachY a ha (larger.append route.reverse)

/-- An omitted candidate vertex cannot belong to the outcome component
after all safely addable candidate vertices have been added. -/
theorem missing_candidate_off_outcome_side {g : Diagram V} {A O Z : V → Prop} {y q : V}
    (different : ¬ A y) (yRoot : roots g A y y) (permitted : Subset O (allowed g A y))
    (hZ : valid g A y Z) (candidate : O q)
    (missing : ¬ enlarged (properBackdoor g A y) A O Z q) :
    let h := properBackdoor g A y
    let zPlus := enlarged h A O Z
    ¬ Reach (avoiding (augment h (closure h A y zPlus)) zPlus) y q := by
  dsimp only
  intro route
  let h := properBackdoor g A y
  let add := added h A O Z
  let zPlus := enlarged h A O Z
  have safe := outcome_side_separated different yRoot (valid_enlarged yRoot permitted hZ)
    (permitted candidate) missing route
  have original : separated h A q Z := by
    intro a ha
    have before : SetSeparated h a add Z := fun _ member => member.2.2 a ha
    have noSource : ¬ add a := fun member => source_outside_allowed ha (permitted member.1)
    have after : SetSeparated h a (One q) (Union Z add) := by
      intro v eq
      change v = q at eq
      exact eq.symm ▸ safe a ha
    exact graphical_contraction noSource before after q (.inr rfl)
  exact missing (.inr ⟨candidate, fun hz => missing (.inl hz), original⟩)

theorem ancestral_boundary_le_shared {g : Diagram V} {A O Z : V → Prop} {y : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ A y) (yRoot : roots g A y y)
    (permitted : Subset O (allowed g A y)) (ancestralInCandidate : Subset (ssr g A y) O)
    (hZ : valid g A y Z) : Subset (ssr g A y) (shared (properBackdoor g A y) A O Z) := by
  intro q ancestral
  refine ⟨ancestralInCandidate ancestral, ?_⟩
  by_cases member : Z q
  · exact .inl member
  · let h := properBackdoor g A y
    have boundaryAtZ :
        boundary h (closure h A y Z) (roots g A y) q :=
      boundary_mono (closure_mono (fun {x} hx => (False.elim hx : Z x))) ancestral
    obtain ⟨_, w, root, attached⟩ := boundaryAtZ
    have route : Reach (avoiding (augment h (closure h A y Z)) Z) y q :=
      .step (root_reaches_outcome irrefl hZ root).reverse
        (.inl ⟨fun inZ => root_outside_allowed root (hZ.1 inZ), member, attached⟩)
    exact .inr ⟨ancestralInCandidate ancestral, member,
      outcome_side_separated different yRoot hZ (permitted (ancestralInCandidate ancestral)) member route⟩

/-- If every boundary vertex of the enlarged ancestor graph is among the
retained candidate covariates, deletion preserves validity and separates the
removed covariates from the outcome. -/
theorem middle_deletion_from_boundary {g : Diagram V} {A O Z : V → Prop} {y : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ A y) (yRoot : roots g A y y)
    (permitted : Subset O (allowed g A y)) (hZ : valid g A y Z)
    (withinCandidate : let h := properBackdoor g A y
      Subset (boundary h (closure h A y (enlarged h A O Z)) (roots g A y)) O) :
    let h := properBackdoor g A y
    let B := shared h A O Z
    valid g A y B ∧ ∀ q, removed O Z q → MSeparated h (Union A B) y q := by
  classical
  let h := properBackdoor g A y
  let plus := enlarged h A O Z
  let B := shared h A O Z
  let within := closure h A y plus
  have hPlus := valid_enlarged yRoot permitted hZ
  have bAllowed : Subset B (allowed g A y) := fun {_} hb => permitted hb.1
  have boundaryInB : Subset (boundary h within (roots g A y)) B := by
    intro q hb
    have candidate := withinCandidate hb
    refine ⟨candidate, ?_⟩
    apply Classical.byContradiction
    intro missing
    obtain ⟨_, w, root, attached⟩ := hb
    have route : Reach (avoiding (augment h within) plus) y q :=
      .step (root_reaches_outcome irrefl hPlus root).reverse
        (.inl ⟨fun hz => root_outside_allowed root (hPlus.1 hz), missing, attached⟩)
    exact missing_candidate_off_outcome_side different yRoot permitted hZ candidate missing route
  constructor
  · refine ⟨bAllowed, (separated_iff_no_augmented_reach h A B y different
        (fun hy => root_outside_allowed yRoot (bAllowed hy))
        (fun a ha hz => source_outside_allowed ha (bAllowed hz))).mpr ?_⟩
    intro a ha route
    have bigger : Reach (avoiding (augment h within) B) a y := by
      apply Reach.inclusion _ route
      rintro u v ⟨hu, hv, adj⟩
      exact ⟨hu, hv, augment_mono (closure_mono (fun {_} hb => hb.2)) adj⟩
    exact reach_stays_outside_boundary boundaryInB (fun root => root_outside_sources root ha)
      bigger yRoot
  · intro q removeQ
    have notRoot : ¬ roots g A y q :=
      fun hq => root_outside_allowed hq (hZ.1 removeQ.1)
    have qNotA : ¬ A q := fun ha => source_outside_allowed ha (hZ.1 removeQ.1)
    have distinct : y ≠ q := fun eq => notRoot (eq ▸ yRoot)
    have yNotAB : ¬ Union A B y := fun hy =>
      hy.elim different (fun hb => root_outside_allowed yRoot (bAllowed hb))
    have qNotAB : ¬ Union A B q := fun hq => hq.elim qNotA (fun hb => removeQ.2 hb.1)
    intro connected
    have route := (augmented_characterization h y q (Union A B) distinct yNotAB qNotAB).mp connected
    have included : Subset (AncestorClosure h y q (Union A B)) within := by
      rintro _ ⟨u, seed | seed | (source | shared), toU⟩
      · exact ⟨u, .inr (.inl seed), toU⟩
      · exact ⟨u, .inr (.inr (.inl (seed.symm ▸ removeQ.1))), toU⟩
      · exact ⟨u, .inl source, toU⟩
      · exact ⟨u, .inr (.inr shared.2), toU⟩
    have back : Reach (avoiding (augment h within) B) q y := by
      apply Reach.inclusion _ route.reverse
      rintro x t ⟨hx, ht, edge⟩
      exact ⟨fun hb => hx (.inr hb), fun hb => ht (.inr hb), augment_mono included edge⟩
    exact reach_stays_outside_boundary boundaryInB notRoot back yRoot


/-- Once the ancestral candidate is included in the retained set,
Condition II allows the final addition of the other candidate vertices. -/
theorem final_addition_separated {g : Diagram V} {A O S Z : V → Prop} {y : V}
    (permitted : Subset O (allowed g A y))
    (conditionII : apart (properBackdoor g A y) A (Difference O S) S)
    (included : Subset S (shared (properBackdoor g A y) A O Z)) :
    let h := properBackdoor g A y
    let B := shared h A O Z
    apart h A (Difference O B) B := by
  dsimp only
  intro q missing a ha connected
  let h := properBackdoor g A y
  let B := shared h A O Z
  let extra := Difference O S
  obtain ⟨i, o, inside, walk, _⟩ := connected
  have inUn (v : V) (inB : B v) : S v ∨ extra v := by
    by_cases inS : S v
    · exact .inl inS
    · exact .inr ⟨inB.1, inS⟩
  have missingExtra : extra q := ⟨missing.1, fun sq => missing.2 (included sq)⟩
  obtain ⟨t, inExtra, last, inner, reduced⟩ :=
    weak_union_walk (fun _ hs => included hs) inUn walk missingExtra
  have distinct : a ≠ t := fun equal =>
    source_outside_allowed ha (permitted (equal.symm ▸ inExtra.1))
  exact conditionII t inExtra a ha
    ((active_walk_iff_mconnected h _ a t distinct).mp ⟨i, last, inner, reduced⟩)

/-- All three graph comparisons on the proper-back-door graph. -/
theorem comparisons_from_boundary {g : Diagram V} {A O Z : V → Prop} {y : V}
    (irrefl : ∀ x, ¬ g.directed x x) (different : ¬ A y)
    (yRoot : roots g A y y) (permitted : Subset O (allowed g A y))
    (ancestralInCandidate : Subset (ssr g A y) O) (hZ : valid g A y Z)
    (conditionII : apart (properBackdoor g A y) A (Difference O (ssr g A y)) (ssr g A y))
    (withinCandidate : let h := properBackdoor g A y
      Subset (boundary h (closure h A y (enlarged h A O Z)) (roots g A y)) O) :
    let h := properBackdoor g A y
    let B := shared h A O Z
    apart h A (added h A O Z) Z ∧
      valid g A y (enlarged h A O Z) ∧ valid g A y B ∧
      (∀ q, removed O Z q → MSeparated h (Union A B) y q) ∧
      apart h A (Difference O B) B := by
  have middle := middle_deletion_from_boundary irrefl different yRoot permitted hZ withinCandidate
  exact ⟨fun _ add => add.2.2, valid_enlarged yRoot permitted hZ, middle.1, middle.2,
    final_addition_separated permitted conditionII
      (ancestral_boundary_le_shared irrefl different yRoot permitted ancestralInCandidate hZ)⟩

end NPAdjustment.JointGraphMoves

#print axioms NPAdjustment.JointGraphMoves.valid_enlarged
#print axioms NPAdjustment.JointGraphMoves.ancestral_boundary_le_shared
#print axioms NPAdjustment.JointGraphMoves.middle_deletion_from_boundary

#print axioms NPAdjustment.JointGraphMoves.comparisons_from_boundary
