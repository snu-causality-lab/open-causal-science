import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointBoundaryPaths

namespace NPAdjustment.JointBoundaryWitnessPaths

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.SetEndpointAugmentation
open NPAdjustment.JointOutcomeBoundary NPAdjustment.JointAdjustmentCandidates NPAdjustment.JointBoundaryPaths

variable {V : Type}

private theorem collider_of_path_interior_aux {g : Diagram V} {within causal : V → Prop}
    {start endpoint : V} {first last : Bool} {inside : List V}
    (path : ColliderPath g within start first endpoint last inside) :
    last = true → causal endpoint → ∀ v ∈ inside, AncestralCollider g causal within v := by
  induction path with
  | single _ _ => intro _ _ v hv; exact (List.not_mem_nil hv).elim
  | prepend _ _ _ _ atVertex rest ih =>
    intro head ending v hv
    rcases List.mem_cons.mp hv with rfl | later
    · exact ⟨atVertex, _, ending, _, head ▸ rest⟩
    · exact ih head ending v later

/-- Every internal vertex of a collider path ending at a proper causal
vertex has a collider suffix to that vertex. -/
theorem collider_of_path_interior {g : Diagram V} {within causal : V → Prop}
    {start endpoint : V} {first : Bool} {inside : List V}
    (path : ColliderPath g within start first endpoint true inside) (ending : causal endpoint) :
    ∀ v ∈ inside, AncestralCollider g causal within v :=
  collider_of_path_interior_aux path rfl ending

private theorem path_refine {g : Diagram V} {within new : V → Prop}
    {start endpoint : V} {first last : Bool} {inside : List V}
    (path : ColliderPath g within start first endpoint last inside)
    (every : ∀ v ∈ inside, new v) : ColliderPath g new start first endpoint last inside := by
  induction path with
  | single ne edge => exact .single ne edge
  | prepend ne₁ ne₂ fresh edge _ _ ih =>
    exact .prepend ne₁ ne₂ fresh edge (every _ List.mem_cons_self)
      (ih (fun v member => every v (List.mem_cons_of_mem _ member)))

/-- Either all internal vertices were selected or there is a last internal
omission and all vertices after it were selected. -/
private theorem last_omission {g : Diagram V} {within selected : V → Prop} {x y : V}
    {i o : Bool} {inside : List V} (path : ColliderPath g within x i y o inside) :
    ColliderPath g (fun v => within v ∧ selected v) x i y o inside ∨
      ∃ u rest, within u ∧ ¬ selected u ∧ ColliderPath g (fun v => within v ∧ selected v) u true y o rest := by
  induction path with
  | single ne mark => exact .inl (.single ne mark)
  | @prepend x u y inner i o ne₁ ne₂ fresh mark atU _ ih =>
    rcases ih with retained | laterOmission
    · by_cases included : selected u
      · exact .inl (.prepend ne₁ ne₂ fresh mark ⟨atU, included⟩ retained)
      · exact .inr ⟨u, inner, atU, included, retained⟩
    · exact .inr laterOmission

/-- An omitted Runge vertex supplies a parity-witness route. After taking
the last omission, the route has an omitted start, an outcome-side endpoint
on a proper causal path, and selected Runge vertices throughout its interior.
Its first mark distinguishes a parent arrow from a bidirected start. -/
theorem missing_runge_path {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (inRunge : runge g sources target x) (omitted : ¬ selected x) :
    ∃ r w first inside, runge g sources target r ∧ ¬ selected r ∧ roots g sources target w ∧
      ColliderPath g (fun v => runge g sources target v ∧ selected v) r first w true inside := by
  let h := properBackdoor g sources target
  let o := runge g sources target
  let causal := roots g sources target
  let e := colliderUniverse g sources target
  have fromCollider (v : V) (member : rungeColliders g sources target v) : o v :=
    (runge_iff_parent_or_collider irrefl different targetRoot adjusts).mpr (.inr (.inl member))
  have refineInteriors {s w : V} {first : Bool} {inside : List V}
      (path : ColliderPath h e s first w true inside) (root : causal w) :
      ColliderPath h o s first w true inside :=
    path_refine path (fun v member => fromCollider v (collider_of_path_interior path root v member))
  have basedPath : ∃ w first inside, causal w ∧ ColliderPath h o x first w true inside := by
    rcases (runge_iff_parent_or_collider irrefl different targetRoot adjusts).mp inRunge with
        parent | collider | colliderParent
    · obtain ⟨permitted, w, root, arrow⟩ := parent
      have ne : x ≠ w := fun same => root_outside_allowed (same.symm ▸ root) permitted
      have head : h.directed x w := ⟨arrow, fun removed => source_outside_allowed removed.1 permitted⟩
      exact ⟨w, false, [], root, .single ne (.inl ⟨rfl, rfl, head⟩)⟩
    · obtain ⟨_, w, root, inside, path⟩ := collider
      exact ⟨w, true, inside, root, refineInteriors path root⟩
    · obtain ⟨c, cColl, arrow⟩ := colliderParent
      have cInRunge := fromCollider c cColl
      obtain ⟨_, w, root, inside, path⟩ := cColl
      by_cases appears : x ∈ inside
      · obtain ⟨_, w', root', inner, suffix⟩ := collider_of_path_interior path root x appears
        exact ⟨w', true, inner, root', refineInteriors suffix root'⟩
      · have ne₁ : x ≠ c := by
          intro same
          subst c
          exact irrefl x arrow.1
        have ne₂ : x ≠ w := fun same => inRunge.1 (same.symm ▸ root)
        exact ⟨w, false, c :: inside, root,
          .prepend ne₁ ne₂ appears (.inl ⟨rfl, rfl, arrow⟩) cInRunge
            (refineInteriors path root)⟩
  obtain ⟨w, first, inner, root, p⟩ := basedPath
  have lift {r : V} {start : Bool} {inside : List V}
      (path : ColliderPath h (fun v => o v ∧ selected v) r start w true inside) :
      ColliderPath g (fun v => o v ∧ selected v) r start w true inside :=
    ColliderPath.mono (g := h) (h := g) (fun {_ _} arrow => arrow.1) (fun {_ _} arrow => arrow) path
  rcases last_omission (selected := selected) p with retained | ⟨u, rest, inO, no, suffix⟩
  · exact ⟨x, w, first, inner, inRunge, omitted, root, lift retained⟩
  · exact ⟨u, w, true, rest, inO, no, root, lift suffix⟩

end NPAdjustment.JointBoundaryWitnessPaths

#print axioms NPAdjustment.JointBoundaryWitnessPaths.collider_of_path_interior
#print axioms NPAdjustment.JointBoundaryWitnessPaths.missing_runge_path
