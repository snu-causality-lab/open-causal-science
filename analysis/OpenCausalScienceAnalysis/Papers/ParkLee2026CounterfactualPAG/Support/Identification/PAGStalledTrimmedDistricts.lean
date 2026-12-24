import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledSelectedInnerPaths
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledHedgeLinks
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking

/-! The two districts about the latest selected target root
satisfy the trimmed hedge conditions. -/

namespace CtfLean.PAGStalledTrimmedDistricts

open BowDownward LatentProjection MaximalProjectionCompletion AridInducingPaths LEGRanking LEGMarkSelection
open FiniteExogenous InvisibleMAGBow PAGInvisibleArrowComposition PAGStalledHedgeLinks
open PAGParallelPcActualPath PAGParallelSelectedPcSource

variable {V : Type} {mag : Diagram V}

private theorem reverse_spouse_path {scope : V → Prop} {x y : V}
    (route : Ancestor (WithinSpouse mag scope) x y) : Ancestor (WithinSpouse mag scope) y x := by
  induction route with
  | refl => exact .refl _
  | tail _ step ih =>
    exact ancestor_trans (.tail (.refl _) ⟨step.2.1, step.1, step.2.2.elim Or.inr Or.inl⟩) ih

private theorem lifts_scope {scope larger : V → Prop}
    (keeps : ∀ x, scope x → larger x) {x y : V}
    (route : Ancestor (WithinSpouse mag scope) x y) : Ancestor (WithinSpouse mag larger) x y :=
  ancestor_mono (r := WithinSpouse mag scope) (fun ⦃_ _⦄ h => ⟨keeps _ h.1,keeps _ h.2.1,h.2.2⟩) route

theorem headed_pc_path_links_back_to_start {scope : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (route : ActualPcPath mag scope s a t b middle) (head : a = true)
    (atStart : scope s) (atEnd : scope t) :
    LinksToDistrict mag scope t s := by
  induction route with
  | single edge =>
    rcases edge with paired | ⟨tail, _⟩ | ⟨_, unseen⟩
    · exact .inl (.tail (.refl _) ⟨atEnd,atStart,paired.elim Or.inr Or.inl⟩)
    · exact (Bool.false_ne_true (tail.symm.trans head)).elim
    · exact .inr ⟨_,atStart,unseen,.refl _⟩
  | prepend edge atNext _ ih =>
    rcases edge with paired | ⟨tail, _⟩ | ⟨tail, _⟩
    · rcases ih rfl atNext atEnd with spouses | ⟨child,present,unseen,spouses⟩
      · exact .inl (.tail spouses ⟨atNext,atStart,paired.elim Or.inr Or.inl⟩)
      · exact .inr ⟨child,present,unseen,.tail spouses ⟨atNext,atStart,paired.elim Or.inr Or.inl⟩⟩
    · exact (Bool.false_ne_true (tail.symm.trans head)).elim
    · cases tail

def RootDistrict (mag : Diagram V) (scope : V → Prop) (root x : V) : Prop :=
  scope x ∧ Ancestor (WithinSpouse mag scope) root x

private theorem path_within_root_district {scope : V → Prop} {root x : V}
    (path : Ancestor (WithinSpouse mag scope) root x) :
    Ancestor (WithinSpouse mag (RootDistrict mag scope root)) root x := by
  induction path with
  | refl => exact .refl _
  | tail prior edge ih =>
    exact .tail ih ⟨⟨edge.1,prior⟩,⟨edge.2.1,.tail prior edge⟩,edge.2.2⟩

def HasLinkedChild (mag : Diagram V) (scope : V → Prop) (x : V) : Prop :=
  (∃ y, scope y ∧ InvisibleDirectedEdge mag x y) ∨
  (∃ y, scope y ∧ mag.directed x y ∧ Ancestor (WithinSpouse mag scope) x y)

private theorem child_relationship {scope : V → Prop} {x : V}
    (child : HasLinkedChild mag scope x) :
    ∃ y, scope y ∧ mag.directed x y ∧ LinksToDistrict mag scope x y := by
  rcases child with ⟨y,hy,invisible⟩ | ⟨y,hy,directed,path⟩
  · exact ⟨y,hy,invisible.1,.inr ⟨y,hy,invisible,.refl _⟩⟩
  · exact ⟨y,hy,directed,.inl path⟩

private theorem all_selected_link_to_root [Fintype V] (valid : BaseMAG mag)
    (rank : V → Nat) (ranked : ∀ x y, mag.directed x y → rank x < rank y)
    {S C : V → Prop} {root : V} (inner : ∀ x, C x → S x)
    (innerLinks : ∀ x, C x → LinksToDistrict mag C x root)
    (children : ∀ x, S x → ¬ C x → HasLinkedChild mag S x)
    {x : V} (start : S x) : LinksToDistrict mag S x root := by
  classical
  let reached := Finset.univ.filter (fun y => S y ∧ LinksToDistrict mag S x y)
  have inhabited : reached.Nonempty :=
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,start,.inl (.refl _)⟩⟩
  obtain ⟨latest,listed,last⟩ := Finset.exists_max_image reached rank inhabited
  obtain ⟨_, active, relation⟩ := Finset.mem_filter.mp listed
  have hitInner : C latest := by
    apply Classical.byContradiction
    intro outside
    obtain ⟨y, stays, arrow, link⟩ := child_relationship (children latest active outside)
    have goes : y ∈ reached := Finset.mem_filter.mpr ⟨Finset.mem_univ _,stays,
      links_to_district_transitive valid relation link⟩
    exact Nat.not_lt_of_ge (last y goes) (ranked latest y arrow)
  have remaining : LinksToDistrict mag S latest root := by
    rcases innerLinks latest hitInner with route | ⟨y,hy,unseen,route⟩
    · exact .inl (lifts_scope inner route)
    · exact .inr ⟨y,inner y hy,unseen,lifts_scope inner route⟩
  exact links_to_district_transitive valid relation remaining

/-- Direct construction of the data in Jaber et al. (2019), Lemma 3.
The intervention condition excludes an invisible arrow crossing into
the original outcome, using the original full PAG. -/
theorem linked_sources_yield_trimmed_districts [Fintype V] (valid : BaseMAG mag)
    (finite : Enumerated V) {S C intervention : V → Prop} {root : V}
    (rootIn : C root) (inner : ∀ x, C x → S x)
    (innerLinks : ∀ x, C x → LinksToDistrict mag C x root)
    (children : ∀ x, S x → ¬ C x → HasLinkedChild mag S x)
    (someIntervention : ∃ x, S x ∧ intervention x)
    (crossVisible : ∀ x y, S x → S y → intervention x → ¬ intervention y →
      ¬ InvisibleDirectedEdge mag x y) :
    let I := RootDistrict mag C root
    let O := RootDistrict mag S root
    I root ∧ (∀ x, I x → O x) ∧
    (∀ x y, I x → I y → Ancestor (WithinSpouse mag I) x y) ∧
    (∃ x, O x ∧ intervention x) ∧
    ∀ x, O x → ¬ I x →
      ∃ y, O y ∧ mag.directed x y ∧ Ancestor (WithinSpouse mag O) x y := by
  classical
  dsimp only
  obtain ⟨rank, ranks⟩ := finite_acyclic_has_ranking finite mag (fun {_ _} => valid.acyclic _ _)
  have linked (x : V) (here : S x) : LinksToDistrict mag S x root :=
    all_selected_link_to_root valid rank (fun _ _ edge => ranks edge) inner innerLinks children here
  have intoOuter {x : V} (inX : RootDistrict mag C root x) : RootDistrict mag S root x :=
    ⟨inner x inX.1,lifts_scope inner inX.2⟩
  have innerRoute {x y : V} (first : RootDistrict mag C root x) (second : RootDistrict mag C root y) :
      Ancestor (WithinSpouse mag (RootDistrict mag C root)) x y :=
    ancestor_trans (reverse_spouse_path (path_within_root_district first.2))
      (path_within_root_district second.2)
  have outerRoute {x y : V} (first : RootDistrict mag S root x) (second : RootDistrict mag S root y) :
      Ancestor (WithinSpouse mag (RootDistrict mag S root)) x y :=
    ancestor_trans (reverse_spouse_path (path_within_root_district first.2))
      (path_within_root_district second.2)
  refine ⟨⟨rootIn,.refl _⟩, fun _ => intoOuter, fun _ _ => innerRoute, ?_, ?_⟩
  · let pool := Finset.univ.filter (fun x => S x ∧ intervention x)
    have occupied : pool.Nonempty := by
      obtain ⟨x,supplied,external⟩ := someIntervention
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,supplied,external⟩⟩
    obtain ⟨latest,listed,upper⟩ := Finset.exists_max_image pool rank occupied
    obtain ⟨_,present,external⟩ := Finset.mem_filter.mp listed
    have district : RootDistrict mag S root latest := by
      rcases linked latest present with inDistrict | ⟨y,hy,unseen,_⟩
      · exact ⟨present,reverse_spouse_path inDistrict⟩
      · have inOutcome : ¬ intervention y := fun also => Nat.not_lt_of_ge
          (upper y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,also⟩)) (ranks unseen.1)
        exact (crossVisible latest y present hy external inOutcome unseen).elim
    exact ⟨latest,district,external⟩
  · intro x inOuter notInner
    by_cases target : C x
    · rcases innerLinks x target with already | ⟨y,hy,unseen,route⟩
      · exact (notInner ⟨target,reverse_spouse_path already⟩).elim
      · have stays := intoOuter ⟨hy,reverse_spouse_path route⟩
        exact ⟨y,stays,unseen.1,outerRoute inOuter stays⟩
    rcases children x inOuter.1 target with ⟨y,hy,unseen⟩ | ⟨y,hy,directed,route⟩
    · rcases linked y hy with already | ⟨z,hz,next,route⟩
      · have stays : RootDistrict mag S root y := ⟨hy,reverse_spouse_path already⟩
        exact ⟨y,stays,unseen.1,outerRoute inOuter stays⟩
      · have stays : RootDistrict mag S root z := ⟨hz,reverse_spouse_path route⟩
        exact ⟨z,stays,(invisible_arrows_compose valid unseen next).1,outerRoute inOuter stays⟩
    · have stays : RootDistrict mag S root y := ⟨hy,ancestor_trans inOuter.2 route⟩
      exact ⟨y,stays,directed,outerRoute inOuter stays⟩

#print axioms headed_pc_path_links_back_to_start
#print axioms linked_sources_yield_trimmed_districts

end CtfLean.PAGStalledTrimmedDistricts
