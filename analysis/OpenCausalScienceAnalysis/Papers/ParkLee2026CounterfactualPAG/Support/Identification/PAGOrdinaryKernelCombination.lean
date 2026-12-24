import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

/-! The ordinary-kernel downset identity in Appendix G. Both factors
on both sides are evaluated at the same full assignment. -/

namespace CtfLean.PAGOrdinaryKernelCombination

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGResponseRepresentation LoyalMAGCompletion AridInducingPaths
open NestedIntrinsicClosure PAGParallelPrefixPc PAGParallelAncestry
open PAGRootedCompletion PAGVisibleColliderTransfer PAGSemanticCircleBuckets
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization

variable {V : Type} {reference : Diagram V}

/-- Arcs of the manuscript's precedence graph before restricting to D. -/
def PrecedenceArc (reference : Diagram V) (p x : V) : Prop :=
  PcIncidence reference p false x false ∧
    (InvariantHead reference p x ∨ CirclePair reference p x)

private theorem reverse_adj {p x : V} (edge : GraphAdj reference p x) :
    GraphAdj reference x p :=
  edge.elim (fun h => .inr (.inl h))
    (fun h => h.elim Or.inl (fun spouse => .inr (.inr (spouse.elim Or.inr Or.inl))))

private theorem head_forward {p x : V} {atP atX : Bool}
    (edge : PcIncidence reference p atP x atX) (head : InvariantHead reference p x) :
    PrecedenceArc reference p x :=
  ⟨⟨edge.1, edge.2.1, edge.2.2.1, nofun, nofun⟩, .inl head⟩

private theorem head_backward {p x : V} {atP atX : Bool}
    (edge : PcIncidence reference p atP x atX) (head : InvariantHead reference x p) :
    PrecedenceArc reference x p :=
  ⟨⟨reverse_adj edge.1, edge.2.2.1, edge.2.1, nofun, nofun⟩, .inl head⟩

private theorem reaches_path_start_with_head {D : V → Prop} {p x : V} {a b : Bool}
    {middle : List V} (route : PcPath reference D p a x b middle)
    (head : a = true) (keepP : D p) (keepX : D x) :
    ReachWithin (PrecedenceArc reference) D x p := by
  induction route with
  | single _ edge =>
    exact (ReachWithin.refl keepX).tail (head_backward edge (edge.2.2.2.1 head)) keepP
  | prepend _ _ _ edge inside _ ih =>
    exact (ih rfl inside keepX).tail (head_backward edge (edge.2.2.2.1 head)) keepP

/-- The common upper component has a representative in the induced set. -/
theorem pc_related_have_common_upper {inside : V → Prop} {s t : V}
    (related : PcRelated reference inside s t) :
    ∃ u, inside u ∧ ReachWithin (PrecedenceArc reference) inside s u ∧
      ReachWithin (PrecedenceArc reference) inside t u := by
  obtain ⟨inS, inT, equal | ⟨middle, path⟩⟩ := related
  · subst t
    exact ⟨s, inS, .refl inS, .refl inS⟩
  classical
  cases path with
  | single _ edge =>
    by_cases forward : InvariantHead reference s t
    · exact ⟨t, inT, (ReachWithin.refl inS).tail (head_forward edge forward) inT, .refl inT⟩
    by_cases backward : InvariantHead reference t s
    · exact ⟨s, inS, .refl inS, (ReachWithin.refl inT).tail (head_backward edge backward) inS⟩
    exact ⟨t, inT, (ReachWithin.refl inS).tail ⟨edge, .inr ⟨forward, backward⟩⟩ inT, .refl inT⟩
  | @prepend _ x _ _ _ _ _ _ _ edge inX tail =>
    exact ⟨x, inX, (ReachWithin.refl inS).tail (head_forward edge (edge.2.2.2.2 rfl)) inX,
      reaches_path_start_with_head tail rfl inX inT⟩

def Downset (reference : Diagram V) (ambient cluster : V → Prop) : Prop :=
  (∀ x, cluster x → ambient x) ∧
    ∀ x y, ReachWithin (PrecedenceArc reference) ambient x y → cluster y → cluster x

private theorem no_pc_between_exclusive_parts {D A B : V → Prop}
    (left : Downset reference D A) (right : Downset reference D B)
    {s t : V} (exclusiveLeft : A s ∧ ¬ B s) (exclusiveRight : B t ∧ ¬ A t)
    (related : PcRelated reference (fun x => A x ∨ B x) s t) : False := by
  obtain ⟨u, side, first, second⟩ := pc_related_have_common_upper related
  have lift (x : V) (membership : A x ∨ B x) : D x :=
    membership.elim (left.1 x) (right.1 x)
  exact side.elim (fun h => exclusiveRight.2 (left.2 t u (second.weaken lift) h))
    (fun h => exclusiveLeft.2 (right.2 s u (first.weaken lift) h))

/-- Graph-uniform downset combination, using actual spouse districts
inside A ∪ B, including in diagrams with bows. -/
theorem kernelMass_downsets_union_intersection {actual mag : Diagram V}
    (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (diagram : CompatibleWith mag actual)
    {D A B : V → Prop} (left : Downset reference D A) (right : Downset reference D B)
    {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compat : ∀ X Y, Nonadjacent (Spouses actual) X Y →
      Independent (mass law) (model.stateBlock X) (model.stateBlock Y))
    (row : Valuation Value) :
    kernelMass model.toModel law (fun x => A x ∨ B x) row *
        kernelMass model.toModel law (fun x => A x ∧ B x) row =
      kernelMass model.toModel law A row * kernelMass model.toModel law B row := by
  classical
  let U := fun x => A x ∨ B x
  let L := fun x => U x ∧ ∃ y, (A y ∧ ¬ B y) ∧ Ancestor (WithinSpouse actual U) y x
  let R := fun x => U x ∧ ¬ L x
  let LB := fun x => L x ∧ B x
  let RA := fun x => R x ∧ A x
  have inA (x : V) (item : L x) : A x := by
    apply Classical.byContradiction
    intro outA
    have inB : B x := item.1.resolve_left outA
    obtain ⟨_, y, exclusive, path⟩ := item
    exact no_pc_between_exclusive_parts left right exclusive ⟨inB, outA⟩
      (finite_actual_class_districts_in_original_pc refMAG finite actual mag targetMAG equiv
        diagram U y x (.inl exclusive.1) (.inr inB) path)
  have inB (x : V) (item : R x) : B x := by
    apply Classical.byContradiction
    intro outB
    have leftSide := item.1.resolve_right outB
    exact item.2 ⟨item.1, x, ⟨leftSide, outB⟩, .refl x⟩
  have separated : Nonadjacent (Spouses actual) L R := by
    refine ⟨fun _ l r => r.2 l, ?_⟩
    rintro x y ⟨member, z, exclusive, path⟩ r
    have blocks (edge : Spouses actual x y) : False :=
      r.2 ⟨r.1, z, exclusive, .tail path ⟨member, r.1, edge⟩⟩
    exact ⟨blocks, fun rev => blocks (rev.elim Or.inr Or.inl)⟩
  have factor {X Y : V → Prop} (subL : ∀ x, X x → L x) (subR : ∀ x, Y x → R x) :
      kernelMass model.toModel law (fun x => X x ∨ Y x) row =
        kernelMass model.toModel law X row * kernelMass model.toModel law Y row :=
    kernelMass_split model law X Y row (compat X Y
      ⟨fun x hx hy => separated.1 x (subL x hx) (subR x hy),
        fun x y hx hy => separated.2 x y (subL x hx) (subR y hy)⟩)
  have union : U = fun x => L x ∨ R x := by
    funext x
    apply propext
    exact ⟨fun h => if l : L x then .inl l else .inr ⟨h,l⟩,
      fun h => h.elim And.left And.left⟩
  have A_split : A = fun x => L x ∨ RA x := by
    funext x
    apply propext
    constructor
    · intro a
      by_cases l : L x
      · exact .inl l
      · exact .inr ⟨⟨.inl a, l⟩, a⟩
    · exact fun h => h.elim (inA x) And.right
  have B_split : B = fun x => LB x ∨ R x := by
    funext x
    apply propext
    constructor
    · intro b
      by_cases l : L x
      · exact .inl ⟨l,b⟩
      · exact .inr ⟨.inr b, l⟩
    · exact fun h => h.elim And.right (inB x)
  have intersection : (fun x => A x ∧ B x) = fun x => LB x ∨ RA x := by
    funext x
    apply propext
    constructor
    · rintro ⟨a,b⟩
      by_cases l : L x
      · exact .inl ⟨l,b⟩
      · exact .inr ⟨⟨.inl a,l⟩,a⟩
    · rintro (⟨l,b⟩ | ⟨r,a⟩)
      · exact ⟨inA x l,b⟩
      · exact ⟨a,inB x r⟩
  change kernelMass model.toModel law U row * _ = _
  have u := (congrArg (fun S => kernelMass model.toModel law S row) union).trans
    (factor (X := L) (Y := R) (fun _ => id) (fun _ => id))
  have a := (congrArg (fun S => kernelMass model.toModel law S row) A_split).trans
    (factor (X := L) (Y := RA) (fun _ => id) (fun _ => And.left))
  have b := (congrArg (fun S => kernelMass model.toModel law S row) B_split).trans
    (factor (X := LB) (Y := R) (fun _ => And.left) (fun _ => id))
  have i := (congrArg (fun S => kernelMass model.toModel law S row) intersection).trans
    (factor (X := LB) (Y := RA) (fun _ => And.left) (fun _ => And.left))
  rw [u, a, b, i]
  ac_rfl

#print axioms pc_related_have_common_upper
#print axioms kernelMass_downsets_union_intersection

end CtfLean.PAGOrdinaryKernelCombination
