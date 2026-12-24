import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelBucketPcPaths
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SelectedPAGInvisibleArrow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGSeedFromPAG

/-! Use one vertex from each path bucket as a source in one selected
standard MAG. The path keeps its collider marks and invisible endpoints. -/

namespace CtfLean.PAGParallelSelectedPcSource

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion LoyalHeadSaturatedPaths InvariantMarkBalance InvariantDiscriminatingPrefix
open PAGVisibleColliderTransfer PAGRootedCompletion
open PAGParallelPrefixPc PAGParallelBucketPcPaths PAGStandardAugmentation
open SelectedBucketInvisibleArrow SelectedPAGInvisibleArrow InvisibleMAGBow
open PAGBucketReachability PAGParallelActiveRoutes PAGParallelOrientedRows
open PAGParallelAncestry PAGBucketElimination

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

def pathVertices (s t : V) (middle : List V) : List V := s :: (middle ++ [t])

private theorem vertex_uniqueness {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket inside s a t b middle) :
    ∀ p x, p ∈ pathVertices s t middle → x ∈ pathVertices s t middle →
      bucket p = bucket x → p = x := by
  induction path with
  | single different _ =>
    intro p x inP inX same
    simp [pathVertices] at inP inX
    rcases inP with rfl | rfl <;> rcases inX with rfl | rfl
    · rfl
    · exact (different same).elim
    · exact (different same.symm).elim
    · rfl
  | @prepend source next target interior _ _ outside different prior _ _ _ ih =>
    have separate : ∀ x ∈ pathVertices next target interior, bucket source ≠ bucket x := by
      intro x member
      unfold pathVertices at member
      rcases List.mem_cons.mp member with rfl | later
      · exact outside
      · rcases List.mem_append.mp later with middle | last
        · exact prior x middle
        · exact fun h => different (h.trans (congrArg bucket (List.mem_singleton.mp last)))
    intro p x inP inX same
    rcases List.mem_cons.mp inP with rfl | priorP
    · rcases List.mem_cons.mp inX with rfl | priorX
      · rfl
      · exact (separate x priorX same).elim
    · rcases List.mem_cons.mp inX with rfl | priorX
      · exact (separate p priorP same.symm).elim
      · exact ih p x priorP priorX same

theorem path_selects_one_source_per_bucket {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket inside s a t b middle) :
    OneSourcePerBucket bucket (· ∈ pathVertices s t middle) :=
  vertex_uniqueness path

theorem path_vertices_stay_in_scope {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket inside s a t b middle)
    (left : inside s) (right : inside t) :
    ∀ x ∈ pathVertices s t middle, inside x := by
  induction path with
  | single _ _ =>
    intro x member
    have atEnd := List.mem_cons.mp member
    rcases atEnd with rfl | there
    · exact left
    · exact (List.mem_singleton.mp there).symm ▸ right
  | prepend _ _ _ _ admitted _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact left
    · exact ih admitted right x later

private theorem adj_reverse {base : Diagram V} {p x : V} (adj : GraphAdj base p x) : GraphAdj base x p := by
  rcases adj with forward | backward | spouse
  · exact .inr (.inl forward)
  · exact .inl backward
  · exact .inr (.inr (spouse.elim Or.inr Or.inl))

private theorem completed_spouses_invariant {circles : Diagram V} {p x : V}
    (pair : Spouses (completeWith reference circles) p x) :
    GraphAdj reference p x ∧ InvariantHead reference p x ∧ InvariantHead reference x p := by
  rcases pair with direct | reverse
  · exact direct
  · exact ⟨adj_reverse reverse.1, reverse.2.2, reverse.2.1⟩

private theorem visibility_returns_to_reference {complete : Diagram V} (refMAG : BaseMAG reference)
    (valid : BaseMAG complete) (eqv : MarkovEquivalent reference complete) {s t : V}
    (visible : InvariantVisibility complete s t) : InvariantVisibility reference s t := by
  obtain ⟨arrow, d, middle, simple, nonadjacent, route⟩ := visible
  have back := MarkovEquivalent.symm eqv
  have equivalence (candidate : Diagram V) (shared : MarkovEquivalent reference candidate) :=
    MarkovEquivalent.trans back shared
  have path : InvariantParentColliderPrefix reference t d middle s := by
    clear arrow simple nonadjacent
    induction route with
    | edge head => exact .edge (fun c m e => head c m (equivalence c e))
    | prepend head parent reversed _ ih =>
      exact .prepend (fun c m e => head c m (equivalence c e))
        (fun c m e => parent c m (equivalence c e)) (fun c m e => reversed c m (equivalence c e)) ih
  exact ⟨fun c m e => arrow c m (equivalence c e), d, middle, simple,
    fun adjacency => nonadjacent ((equivalent_same_skeleton refMAG valid eqv d t).mp adjacency), path⟩

set_option maxHeartbeats 1000000 in
theorem selected_pc_arrow_preserves_invisibility
    (refMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (uniform : UniformOutsideSpouses bucket (headSaturated reference))
    {circles : Diagram V} {selected : V → Prop}
    (valid : BaseMAG (completeWith reference circles))
    (equiv : MarkovEquivalent reference (completeWith reference circles))
    (orientation : BucketOrientation bucket (possibleParent reference) (completeWith reference circles).directed selected)
    {s t : V} (source : selected s) (arrow : (completeWith reference circles).directed s t)
    (original : ¬ InvariantVisibility reference s t) :
    InvisibleDirectedEdge (completeWith reference circles) s t := by
  let complete := completeWith reference circles
  have invariance {x y : V} (head : InvariantHead reference x y) : InvariantHead complete x y :=
    fun c m e => head c m (MarkovEquivalent.trans equiv e)
  have noInside : NoInternalSpouses bucket complete := by
    intro x y same spouse
    have recorded := completed_spouses_invariant spouse
    exact ((membership x y recorded.1).mp same).1 recorded.2.1
  have pairs : UniformOutsideSpouses bucket complete := uniform
  have outsideHead (p x : V) (outside : bucket p ≠ bucket x) (head : HeadInto complete p x) :
      InvariantHead complete p x := by
    apply invariance
    rcases head with ⟨adjacency, ⟨fixed, _⟩ | ⟨pair, _⟩⟩ | paired
    · exact fixed
    · exact (outside ((membership p x adjacency).mpr pair)).elim
    · exact (completed_spouses_invariant paired).2.1
  have allSpouses (p x : V) (paired : Spouses complete p x) :
      InvariantHead complete p x ∧ InvariantHead complete x p :=
    let recorded := completed_spouses_invariant paired
    ⟨invariance recorded.2.1, invariance recorded.2.2⟩
  exact invisibility_persists_in_selected_orientation valid orientation noInside pairs outsideHead allSpouses
    source arrow (fun there => original (visibility_returns_to_reference refMAG valid equiv there))

def ActualPcIncidence (mag : Diagram V) (p : V) (atP : Bool) (x : V) (atX : Bool) : Prop :=
  Spouses mag p x ∨ (atP = false ∧ InvisibleDirectedEdge mag p x) ∨
    (atX = false ∧ InvisibleDirectedEdge mag x p)

theorem selected_pc_incidence
    (refMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (uniform : UniformOutsideSpouses bucket (headSaturated reference))
    {circles : Diagram V} {selected : V → Prop}
    (valid : BaseMAG (completeWith reference circles))
    (equiv : MarkovEquivalent reference (completeWith reference circles))
    (orientation : BucketOrientation bucket (possibleParent reference) (completeWith reference circles).directed selected)
    {p x : V} {atP atX : Bool} (left : selected p) (right : selected x)
    (original : PcIncidence reference p atP x atX) :
    ActualPcIncidence (completeWith reference circles) p atP x atX := by
  let complete := completeWith reference circles
  have exactDirection {s t : V} (directed : complete.directed s t) (head : HeadInto complete t s) : False := by
    rcases head with backwards | spouses
    · exact valid.acyclic s t directed (.tail (.refl _) backwards)
    · exact (valid.ancestral t s spouses).2 (.tail (.refl _) directed)
  rcases (equivalent_same_skeleton refMAG valid equiv p x).mp original.1 with forward | backward | spouse
  · have missing : atP = false := by
      cases atP with
      | false => rfl
      | true => exact (exactDirection forward (original.2.2.2.1 rfl complete valid equiv)).elim
    exact .inr (.inl ⟨missing,
      selected_pc_arrow_preserves_invisibility refMAG membership uniform valid equiv orientation left forward original.2.1⟩)
  · have missing : atX = false := by
      cases atX with
      | false => rfl
      | true => exact (exactDirection backward (original.2.2.2.2 rfl complete valid equiv)).elim
    exact .inr (.inr ⟨missing,
      selected_pc_arrow_preserves_invisibility refMAG membership uniform valid equiv orientation right backward original.2.2.1⟩)
  · exact .inl spouse

#print axioms path_selects_one_source_per_bucket
#print axioms selected_pc_arrow_preserves_invisibility
#print axioms selected_pc_incidence

end CtfLean.PAGParallelSelectedPcSource
