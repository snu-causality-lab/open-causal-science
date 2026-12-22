import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityProjected
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointConditionIObserved

/-! An omitted Runge member or a failure of Condition I supplies the
report and directed-outcome sites of a parity comparison. -/

namespace NPAdjustment.JointParity

open CtfLean.BowDownward CtfLean.WorldTerms
open NPAdjustment.FullDagRouting NPAdjustment.JointOutcomeBoundary
open NPAdjustment.JointProjectionObservedSupport
open NPAdjustment.JointBoundaryWitnessPaths
open NPAdjustment.JointAdjustmentCandidates
open NPAdjustment.OrdinaryProjectionAdapter (projection)

variable {Full : Type} {g : Graph Full} {vis : Full → Prop} {Noise : Full → Type}
variable {A good bad : Full → Prop} {y : Obs vis}

private theorem projected_irrefl (g : Graph Full) (vis : Full → Prop) (v : Full) :
    ¬ (projection g.parent vis).directed v v := by
  intro arrow
  let s : Obs vis := ⟨v, arrow.1⟩
  have port : (projectedDiagram g vis).directed s s := arrow
  exact (Nat.lt_irrefl _) (directed_arrives (projected_directed_port port)).rank_lt

private theorem erase_ancestry {u v : Obs vis}
    (route : Ancestor (projectedDiagram g vis).directed u v) :
    Ancestor (projection g.parent vis).directed u.val v.val := by
  induction route with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih step

private theorem observed_ancestry {u v : Full}
    (route : Ancestor (projection g.parent vis).directed u v) :
    ∀ (seenU : vis u) (seenV : vis v),
      Ancestor (projectedDiagram g vis).directed ⟨u, seenU⟩ ⟨v, seenV⟩ := by
  induction route with
  | refl => exact fun _ _ => .refl _
  | tail _ step ih =>
    intro seenU seenV
    exact .tail (ih seenU step.1) step

private theorem original_ancestry {u v : Full}
    (route : Ancestor (properBackdoor (projection g.parent vis) A y.val).directed u v) :
    Ancestor (projection g.parent vis).directed u v := by
  induction route with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih step.1

private theorem observed_collider {ok : Full → Prop} {u v : Full} {i o : Bool}
    {inside : List Full}
    (path : ColliderPath (projection g.parent vis) ok u i v o inside) :
    ∀ (seenU : vis u) (seenV : vis v), ∃ typed : List (Obs vis),
      typed.map Subtype.val = inside ∧
        ColliderPath (projectedDiagram g vis) (fun s => ok s.val)
          ⟨u, seenU⟩ i ⟨v, seenV⟩ o typed := by
  induction path with
  | single different mark =>
    intro _ _
    exact ⟨[], rfl, .single (fun equal => different (congrArg Subtype.val equal)) mark⟩
  | @prepend u c v rest i o ne₁ ne₂ fresh mark eligible suffix ih =>
    intro seenU seenV
    have seenC := (collider_path_observed (projection_supported g.parent vis) suffix).1
    obtain ⟨typed, same, path⟩ := ih seenC seenV
    refine ⟨⟨c, seenC⟩ :: typed, congrArg (List.cons c) same, .prepend
      (fun equal => ne₁ (congrArg Subtype.val equal))
      (fun equal => ne₂ (congrArg Subtype.val equal)) ?_ mark eligible path⟩
    intro member
    exact fresh (same ▸ List.mem_map_of_mem (f := Subtype.val) member)

private theorem internal_eligibility {d : Diagram Full} {ok : Full → Prop}
    {u v : Full} {i o : Bool} {inside : List Full}
    (path : ColliderPath d ok u i v o inside) : ∀ x ∈ inside, ok x := by
  induction path with
  | single _ _ => simp
  | prepend _ _ _ _ eligible _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact eligible
    · exact ih x later

/-- These fields are exactly the graphical inputs of the strict precision
calculation on original observed variables. -/
structure ComparisonLayout (g : Graph Full) (vis : Full → Prop) (Noise : Full → Type)
    (localBit : (v : Obs vis) → Noise v.val → Bool)
    (A good bad : Full → Prop) (y : Obs vis) where
  reporterStart : Obs vis
  causalRoot : Obs vis
  rootCausal : JointOutcomeBoundary.roots (projection g.parent vis) A y.val causalRoot.val
  reporters : List (Obs vis)
  certificate : ProjectedLayout g vis Noise localBit reporterStart causalRoot y reporters
  treatmentOutside : ∀ (t : {v : Obs vis // A v.val}) k,
    Sum.elim certificate.layout.reporter certificate.layout.suffix k ≠ t.val
  noTreatment : ∀ x : Obs vis, (good x.val ∨ bad x.val) → ¬ A x.val
  noSuffix : ∀ i, ¬ (good (certificate.layout.suffix i).val ∨ bad (certificate.layout.suffix i).val)
  allGood : ∀ i, good (certificate.layout.reporter i).val
  missing : ¬ bad (certificate.layout.reporter 0).val

private theorem comparison_layout_of_path {r w : Full} {inside : List Full}
    {first : Bool} {ok : Full → Prop}
    (different : ¬ A y.val)
    (goodValid : valid (projection g.parent vis) A y.val good)
    (badValid : valid (projection g.parent vis) A y.val bad)
    (root : JointOutcomeBoundary.roots (projection g.parent vis) A y.val w)
    (path : ColliderPath (projection g.parent vis) ok r first w true inside)
    (goodHead : good r) (goodInside : ∀ x ∈ inside, good x)
    (badHead : ¬ bad r)
    (localBit : (v : Obs vis) → Noise v.val → Bool) :
    Nonempty (ComparisonLayout g vis Noise localBit A good bad y) := by
  let p := projection g.parent vis
  have seen := collider_path_observed (projection_supported g.parent vis) path
  let r' : Obs vis := ⟨r, seen.1⟩
  let w' : Obs vis := ⟨w, seen.2.1⟩
  obtain ⟨typed, mapTyped, typedPath⟩ := observed_collider path seen.1 seen.2.1
  have goodSite (v : Obs vis) (member : v ∈ r' :: typed) : good v.val := by
    rcases List.mem_cons.mp member with rfl | inner
    · exact goodHead
    · exact goodInside _ (mapTyped ▸ List.mem_map_of_mem (f := Subtype.val) inner)
  have disjoint (z : Obs vis) (h : z ∈ r' :: typed) :
      ¬ Ancestor (projectedDiagram g vis).directed w' z :=
    fun route => goodValid.1 (goodSite z h) (.inr ⟨w, root, erase_ancestry route⟩)
  have arm : Ancestor p.directed w y.val :=
    original_ancestry (A := A) (y := y) (root_reaches_target root)
  obtain ⟨layout⟩ := layout_of_projected_collider typedPath (observed_ancestry arm w'.property y.property)
    disjoint localBit
  have retained (i : Fin (typed.length + 1)) : good (layout.layout.reporter i).val := by
    rw [layout.reportSites_eq]
    exact goodSite _ (reportSites_mem r' typed i)
  have permitted (z : Obs vis) : (good z.val ∨ bad z.val) → allowed p A y.val z.val :=
    fun selected => selected.elim (fun h => goodValid.1 h) (fun h => badValid.1 h)
  refine ⟨⟨r', w', root, typed, layout, ?_, ?_, ?_, retained, ?_⟩⟩
  · intro t k equal
    cases k with
    | inl i =>
      change layout.layout.reporter i = t.val at equal
      exact source_outside_allowed t.property
        (goodValid.1 (show good t.val.val from equal ▸ retained i))
    | inr i =>
      change layout.layout.suffix i = t.val at equal
      exact no_treated_descendant_of_root (projected_irrefl g vis) different goodValid root t.property
        (erase_ancestry (equal ▸ layout.outcomeArm i))
  · exact fun z selected treated => source_outside_allowed treated (permitted z selected)
  · exact fun i selected => permitted _ selected (.inr ⟨w, root, erase_ancestry (layout.outcomeArm i)⟩)
  · rw [layout.reportSites_eq]
    exact badHead

theorem ComparisonLayout.valid_noSuffix
    {localBit : (v : Obs vis) → Noise v.val → Bool}
    (comparison : ComparisonLayout g vis Noise localBit A good bad y)
    {selected : Full → Prop} (adjusts : valid (projection g.parent vis) A y.val selected)
    (i : Fin (comparison.certificate.length + 1)) :
    ¬ selected (comparison.certificate.layout.suffix i).val :=
  fun taken => adjusts.1 taken (.inr ⟨comparison.causalRoot.val, comparison.rootCausal,
    erase_ancestry (comparison.certificate.outcomeArm i)⟩)

/-- Any valid set omitting a Runge member admits a parity comparison in
which the Runge set sees every report. -/
theorem comparison_layout_missing_runge {x : Full}
    (different : ¬ A y.val)
    (targetRoot : JointOutcomeBoundary.roots (projection g.parent vis) A y.val y.val)
    (badValid : valid (projection g.parent vis) A y.val bad)
    (member : runge (projection g.parent vis) A y.val x) (omitted : ¬ bad x)
    (localBit : (v : Obs vis) → Noise v.val → Bool) :
    Nonempty (ComparisonLayout g vis Noise localBit A
      (runge (projection g.parent vis) A y.val) bad y) := by
  have noLoop := projected_irrefl g vis
  have goodValid := runge_valid noLoop different targetRoot badValid
  obtain ⟨r, w, first, inside, goodHead, badHead, root, path⟩ :=
    missing_runge_path noLoop different targetRoot badValid member omitted
  exact comparison_layout_of_path different goodValid badValid root path goodHead
    (fun v hm => (internal_eligibility path v hm).1) badHead localBit

/-- An observed failure of Condition I admits a parity comparison in
which the witnessing valid set sees every report and the Runge set omits one. -/
theorem comparison_layout_condition_I
    (different : ¬ A y.val)
    (targetRoot : JointOutcomeBoundary.roots (projection g.parent vis) A y.val y.val)
    (failed : NPAdjustment.JointConditionIObserved.observedFailure g.parent vis A y.val)
    (localBit : (v : Obs vis) → Noise v.val → Bool) :
    ∃ good, valid (projection g.parent vis) A y.val good ∧
      (∀ v, good v → vis v) ∧
      Nonempty (ComparisonLayout g vis Noise localBit A good
        (runge (projection g.parent vis) A y.val) y) := by
  obtain ⟨r, w, inside, good, observed, excluded, root, path, goodValid, goodHead, goodInside⟩ := failed
  have badValid := runge_valid (projected_irrefl g vis) different targetRoot goodValid
  have original := ColliderPath.mono (g := properBackdoor (projection g.parent vis) A y.val)
    (h := projection g.parent vis)
    (fun {_ _} arrow => arrow.1) (fun {_ _} arrow => arrow) path
  exact ⟨good, goodValid, observed,
    comparison_layout_of_path different goodValid badValid root original goodHead goodInside
      excluded.2.1 localBit⟩

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.comparison_layout_missing_runge
#print axioms NPAdjustment.JointParity.comparison_layout_condition_I
