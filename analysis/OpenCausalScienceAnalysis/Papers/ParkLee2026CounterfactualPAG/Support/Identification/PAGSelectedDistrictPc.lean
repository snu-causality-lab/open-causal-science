import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledTrimmedDistricts
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalMAGToPc

/-! A finite invisible collider path and the two incoming
links to a common bidirected district are interchangeable. -/

namespace CtfLean.PAGSelectedDistrictPc

open BowDownward LatentProjection MaximalProjectionCompletion AridInducingPaths
open InvisibleMAGBow PAGParallelSelectedPcSource PAGParallelPcActualPath
open PAGStalledHedgeLinks PAGStalledTrimmedDistricts

open private actual_route_relax_endpoints from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalMAGToPc

variable {V : Type} {mag : Diagram V} {inside : V → Prop}

private theorem ActualPcPath.append {s x t : V} {a incoming b : Bool} {left right : List V}
    (first : ActualPcPath mag inside s a x incoming left)
    (atX : inside x) (last : ActualPcPath mag inside x true t b right) (head : incoming = true) :
    ActualPcPath mag inside s a t b (left ++ x :: right) := by
  induction first with
  | single edge => exact .prepend (head ▸ edge) atX last
  | prepend edge kept _ ih => exact .prepend edge kept (ih atX last head)

private theorem ActualPcIncidence.flip {s t : V} {a b : Bool}
    (edge : ActualPcIncidence mag s a t b) : ActualPcIncidence mag t b s a :=
  edge.elim (fun pair => .inl (pair.elim Or.inr Or.inl)) (fun dir => .inr (dir.elim Or.inr Or.inl))

private theorem ActualPcPath.flip {s t : V} {a b : Bool} {route : List V}
    (path : ActualPcPath mag inside s a t b route) :
    ActualPcPath mag inside t b s a route.reverse := by
  induction path with
  | single edge => exact .single (ActualPcIncidence.flip edge)
  | prepend edge kept _ ih =>
    simpa only [List.reverse_cons] using
      ActualPcPath.append ih kept (.single (ActualPcIncidence.flip edge)) rfl

private theorem spouse_walk_gives_headed_path {s t : V} (route : Ancestor (WithinSpouse mag inside) s t) :
    s = t ∨ ∃ middle, ActualPcPath mag inside s true t true middle := by
  induction route with
  | refl => exact .inl rfl
  | tail _ edge ih =>
    rcases ih with rfl | ⟨earlier, path⟩
    · exact .inr ⟨[],.single (.inl edge.2.2)⟩
    · exact .inr ⟨_,ActualPcPath.append path edge.1 (.single (.inl edge.2.2)) rfl⟩

private theorem linked_to_district_gives_headed_path {s root : V}
    (link : LinksToDistrict mag inside s root) :
    s = root ∨ ∃ middle, ActualPcPath mag inside s false root true middle := by
  rcases link with path | ⟨child,childIn,direct,path⟩
  · exact (spouse_walk_gives_headed_path path).imp id (fun ⟨middle,actual⟩ =>
      ⟨middle,actual_route_relax_endpoints actual (fun _ => rfl) id⟩)
  · rcases spouse_walk_gives_headed_path path with rfl | ⟨middle,actual⟩
    · exact .inr ⟨[],.single (.inr (.inl ⟨rfl,direct⟩))⟩
    · exact .inr ⟨child :: middle,.prepend (.inr (.inl ⟨rfl,direct⟩)) childIn actual⟩

theorem actual_pc_path_has_two_links {s t : V} {middle : List V}
    (path : ActualPcPath mag inside s false t false middle) (leftIn : inside s) (rightIn : inside t) :
    ∃ root, inside root ∧ LinksToDistrict mag inside s root ∧ LinksToDistrict mag inside t root := by
  cases path with
  | single edge =>
    rcases edge with pair | ⟨_,direct⟩ | ⟨_,reverse⟩
    · exact ⟨t,rightIn,.inl (.tail (.refl _) ⟨leftIn,rightIn,pair⟩),.inl (.refl _)⟩
    · exact ⟨t,rightIn,.inr ⟨t,rightIn,direct,.refl _⟩,.inl (.refl _)⟩
    · exact ⟨s,leftIn,.inl (.refl _),.inr ⟨s,leftIn,reverse,.refl _⟩⟩
  | prepend edge inRoot later =>
    have rightLink := headed_pc_path_links_back_to_start later rfl inRoot rightIn
    rcases edge with pair | ⟨_,direct⟩ | ⟨impossible,_⟩
    · exact ⟨_,inRoot,.inl (.tail (.refl _) ⟨leftIn,inRoot,pair⟩),rightLink⟩
    · exact ⟨_,inRoot,.inr ⟨_,inRoot,direct,.refl _⟩,rightLink⟩
    · cases impossible

theorem two_links_give_actual_pc_path {s t root : V} (different : s ≠ t) (rootIn : inside root)
    (left : LinksToDistrict mag inside s root) (right : LinksToDistrict mag inside t root) :
    ∃ a b middle, ActualPcPath mag inside s a t b middle := by
  rcases linked_to_district_gives_headed_path left with rfl | ⟨l,first⟩
  · rcases linked_to_district_gives_headed_path right with same | ⟨r,last⟩
    · exact (different same.symm).elim
    · exact ⟨_,_,_,ActualPcPath.flip last⟩
  rcases linked_to_district_gives_headed_path right with rfl | ⟨r,last⟩
  · exact ⟨_,_,_,first⟩
  · exact ⟨_,_,_,ActualPcPath.append first rootIn (ActualPcPath.flip last) rfl⟩

#print axioms actual_pc_path_has_two_links
#print axioms two_links_give_actual_pc_path

end CtfLean.PAGSelectedDistrictPc
