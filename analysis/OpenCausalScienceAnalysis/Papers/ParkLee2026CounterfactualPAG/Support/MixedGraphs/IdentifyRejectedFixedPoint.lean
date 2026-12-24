import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSinks

/-! The rejecting fixed point of the ancestral-district Identify routine
precludes a fixing sequence that reaches the target district. -/

namespace CtfLean.IdentifyRejectedFixedPoint

open IntrinsicSinks

variable {V : Type} {G : Graph V}

private theorem fixing_subset {R S : Vertices V} {order : List V}
    (fixes : FixSeq G R order S) : ∀ x, S x → R x := by
  induction fixes with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun x h => (ih x h).1

private theorem connected_walk {T : Vertices V} (connected : District G T T)
    {x y : V} (hx : T x) (hy : T y) : Walk (biEdge G T) x y := by
  obtain ⟨w, _, membership⟩ := connected
  have back : Walk (biEdge G T) x w := ((membership x).mp hx).2.reverse (by
    intro left right edge
    exact ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
  exact back.trans ((membership y).mp hy).2

private theorem larger_bidirected_walk {T R : Vertices V} {x y : V}
    (walk : Walk (biEdge G T) x y) (incl : ∀ v, T v → R v) :
    Walk (biEdge G R) x y :=
  walk.lift (fun {a b} edge => ⟨incl a edge.1, incl b edge.2.1, edge.2.2⟩)

private theorem keeps_rejecting_set {R S T C : Vertices V} {order : List V}
    (fixes : FixSeq G R order S)
    (including : ∀ v, C v → T v)
    (connected : District G T T)
    (descendant : ∀ v, T v → ¬C v → ∃ d, C d ∧ Walk (arrow G T) v d)
    (before : ∀ v, T v → R v) (after : ∀ v, C v → S v) :
    ∀ v, T v → S v := by
  induction fixes with
  | nil => exact before
  | @cons R x tail S fixable more ih =>
    refine ih ?_ after
    intro v hv
    refine ⟨before v hv, ?_⟩
    intro equal
    subst v
    have outside : ¬ C x := fun inside => (fixing_subset more x (after x inside)).2 rfl
    obtain ⟨d, target, path⟩ := descendant x hv outside
    have directed : Walk (arrow G R) x d := path.lift (fun {_ b} edge =>
      ⟨edge.1, before b edge.2⟩)
    have joined := larger_bidirected_walk (connected_walk connected hv (including d target)) before
    have equal := fixable.2 directed joined
    subst d
    exact outside target

/-- An ancestral fixed point with a proper target retains a member outside
that target along every fixing sequence which keeps the target. -/
theorem rejecting_fixed_point_not_intrinsic {R T C : Vertices V}
    (insideSource : ∀ v, T v → R v) (insideCurrent : ∀ v, C v → T v)
    (connected : District G T T)
    (outsideTarget : ∃ v, T v ∧ ¬ C v)
    (descendant : ∀ v, T v → ¬ C v → ∃ d, C d ∧ Walk (arrow G T) v d) :
    ¬ Intrinsic G R C := by
  rintro ⟨order, remaining, fixes, root, rootIn, membership⟩
  have targetIn (v : V) (hv : C v) : remaining v := ((membership v).mp hv).1
  have TIn := keeps_rejecting_set fixes insideCurrent connected descendant insideSource targetIn
  have rootInTarget : C root := (membership root).mpr ⟨rootIn, .refl _⟩
  obtain ⟨x, hx, outside⟩ := outsideTarget
  have walk := larger_bidirected_walk (connected_walk connected (insideCurrent _ rootInTarget) hx) TIn
  exact outside ((membership x).mpr ⟨TIn x hx, walk⟩)

#print axioms rejecting_fixed_point_not_intrinsic

end CtfLean.IdentifyRejectedFixedPoint
