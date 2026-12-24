import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NestedIntrinsicClosure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelFactorization
import Mathlib.Data.Finset.Image

/-! Bidirected components of the actual retained graph give a finite
partition suitable for the kernel factorization theorem. -/

namespace CtfLean.PAGDistrictPartition

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open AridInducingPaths NestedIntrinsicClosure KernelFactorization

variable {V : Type} {g : Diagram V}

noncomputable def districtAt (g : Diagram V) (retained : Finset V) (source : V) : Finset V := by
  classical
  exact retained.filter (Ancestor (WithinSpouse g (fun x => x ∈ retained)) source)

@[simp] theorem mem_districtAt {retained : Finset V} {source x : V} :
    x ∈ districtAt g retained source ↔ x ∈ retained ∧ Ancestor (WithinSpouse g (fun x => x ∈ retained)) source x := by
  classical
  simp [districtAt]

noncomputable def districts (g : Diagram V) (retained : Finset V) : Finset (Finset V) := by
  classical
  exact retained.image (districtAt g retained)

@[simp] theorem mem_districts {retained block : Finset V} :
    block ∈ districts g retained ↔ DistrictOf g (fun x => x ∈ retained) (fun x => x ∈ block) := by
  classical
  constructor
  · intro listed
    obtain ⟨center, present, rfl⟩ := Finset.mem_image.mp listed
    exact ⟨center, present, fun _ => mem_districtAt⟩
  · rintro ⟨center, present, members⟩
    apply Finset.mem_image.mpr
    exact ⟨center, present, Finset.ext (fun x => mem_districtAt.trans (members x).symm)⟩

private theorem reverse_spouses {retained : Finset V} {x y : V}
    (route : Ancestor (WithinSpouse g (fun x => x ∈ retained)) x y) :
    Ancestor (WithinSpouse g (fun x => x ∈ retained)) y x := by
  induction route with
  | refl => exact .refl _
  | tail _ step ih =>
    exact ancestor_trans (.tail (.refl _) ⟨step.2.1, step.1, step.2.2.elim Or.inr Or.inl⟩) ih

private theorem same_when_intersects {retained first second : Finset V}
    (left : first ∈ districts g retained) (right : second ∈ districts g retained)
    {x : V} (atLeft : x ∈ first) (atRight : x ∈ second) : first = second := by
  obtain ⟨a, _aRetained, aCharacter⟩ := mem_districts.mp left
  obtain ⟨b, _bRetained, bCharacter⟩ := mem_districts.mp right
  have ab := ancestor_trans ((aCharacter x).mp atLeft).2 (reverse_spouses ((bCharacter x).mp atRight).2)
  have ba := reverse_spouses ab
  apply Finset.ext
  intro y
  constructor
  · intro member
    obtain ⟨kept, toward⟩ := (aCharacter y).mp member
    exact (bCharacter y).mpr ⟨kept, ancestor_trans ba toward⟩
  · intro member
    obtain ⟨kept, toward⟩ := (bCharacter y).mp member
    exact (aCharacter y).mpr ⟨kept, ancestor_trans ab toward⟩

private theorem different_districts_separated {retained first second : Finset V}
    (left : first ∈ districts g retained) (right : second ∈ districts g retained) (different : first ≠ second) :
    Nonadjacent (Spouses g) (fun x => x ∈ first) (fun x => x ∈ second) := by
  constructor
  · intro x inLeft inRight
    exact different (same_when_intersects left right inLeft inRight)
  · intro x y inLeft inRight
    obtain ⟨_, _, aCharacter⟩ := mem_districts.mp left
    obtain ⟨_, _, bCharacter⟩ := mem_districts.mp right
    obtain ⟨xKept, centerToX⟩ := (aCharacter x).mp inLeft
    have yKept := ((bCharacter y).mp inRight).1
    have blocked (arrow : Spouses g x y) : False := by
      have alsoLeft := (aCharacter y).mpr ⟨yKept, .tail centerToX ⟨xKept, yKept, arrow⟩⟩
      exact different (same_when_intersects left right alsoLeft inRight)
    exact ⟨blocked, fun arrow => blocked (arrow.elim Or.inr Or.inl)⟩

noncomputable def scopes (g : Diagram V) (retained : Finset V) : List (V → Prop) :=
  (districts g retained).toList.map fun block x => x ∈ block

theorem districts_cover_retained (g : Diagram V) (retained : Finset V) :
    unionOf (scopes g retained) = fun x => x ∈ retained := by
  classical
  funext x
  apply propext
  constructor
  · rintro ⟨block, listed, inside⟩
    obtain ⟨set, actual, rfl⟩ := List.mem_map.mp listed
    obtain ⟨_, _, members⟩ := mem_districts.mp (Finset.mem_toList.mp actual)
    exact ((members x).mp inside).1
  · intro inside
    have contained : districtAt g retained x ∈ districts g retained :=
      Finset.mem_image.mpr ⟨x, inside, rfl⟩
    exact ⟨fun v => v ∈ districtAt g retained x,
      List.mem_map.mpr ⟨districtAt g retained x, Finset.mem_toList.mpr contained, rfl⟩,
      mem_districtAt.mpr ⟨inside, .refl x⟩⟩

theorem districts_are_pairwise_nonadjacent (g : Diagram V) (retained : Finset V) :
    (scopes g retained).Pairwise (Nonadjacent (Spouses g)) := by
  unfold scopes
  rw [List.pairwise_map]
  have nodup : (districts g retained).toList.Nodup := Finset.nodup_toList _
  apply nodup.imp_of_mem
  intro left right inLeft inRight different
  exact different_districts_separated (Finset.mem_toList.mp inLeft) (Finset.mem_toList.mp inRight) different

#print axioms districts_cover_retained
#print axioms districts_are_pairwise_nonadjacent

end CtfLean.PAGDistrictPartition
