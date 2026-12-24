import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableIdentifySupplied
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableTermTable

/-! Compute the bidirected districts of a retained vertex list and the
first supplying experiment for each district. -/

namespace CtfLean.ExecutableRetainedDistricts

open IntrinsicSinks IntrinsicKernelPath IntrinsicSource
open ExecutableIdentify ExecutableIdentifySupplied ExecutableCongruence

variable {V : Type} [DecidableEq V] {Experiment : Type}

/-- Each retained vertex names its computed component. Equal component lists
are removed, with the surviving components in the input vertex order. -/
def districtLists (table : EdgeTable V) (vertices retained : List V) : List (List V) :=
  deduplicate (retained.map (componentList table vertices retained))

theorem districtLists_spec (table : EdgeTable V) (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (retained : List V) (block : V → Prop) :
    District table.graph (asSet retained) block ↔
      ∃ candidate ∈ districtLists table vertices retained, asSet candidate = block := by
  constructor
  · rintro ⟨root, inside, exactly⟩
    refine ⟨componentList table vertices retained root, ?_, ?_⟩
    · exact (mem_deduplicate _).mpr (List.mem_map.mpr ⟨root, inside, rfl⟩)
    · rw [componentList_correct table vertices covers retained root]
      exact funext fun x => propext (exactly x).symm
  · rintro ⟨candidate, listed, rfl⟩
    obtain ⟨root, inside, rfl⟩ := List.mem_map.mp ((mem_deduplicate _).mp listed)
    rw [componentList_correct table vertices covers retained root]
    exact ⟨root, inside, fun _ => Iff.rfl⟩

/-- Compute one answer per retained district, preserving the selected
experiment index when a kernel is supplied. -/
def districtSources (table : EdgeTable V) (vertices retained : List V)
    (experimentIDs : List Experiment) (experiments : Experiment → List V) :
    List (List V × Option Experiment) :=
  (districtLists table vertices retained).map fun block =>
    (block, firstAvailable table vertices experimentIDs experiments block)

/-- All required district kernels are supplied, including the empty product. -/
def allDistrictsAvailable (table : EdgeTable V) (vertices retained : List V)
    (experimentIDs : List Experiment) (experiments : Experiment → List V) : Bool :=
  (districtSources table vertices retained experimentIDs experiments).all fun source => source.2.isSome

variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

theorem allDistrictsAvailable_spec (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ v, v ∈ vertices) (retained : List V)
    (experimentIDs : List Experiment) (complete : ∀ q, q ∈ experimentIDs)
    (experiments : Experiment → List V) :
    allDistrictsAvailable table vertices retained experimentIDs experiments = true ↔
      ∀ block, District (ambient graph bidirected) (asSet retained) block →
        IsSuppliedIntrinsic graph bidirected experiments block := by
  simp only [allDistrictsAvailable, districtSources, List.all_eq_true, List.mem_map]
  constructor
  · intro computes block district
    rw [← sameGraph] at district
    obtain ⟨candidate, listed, same⟩ := (districtLists_spec table vertices covers retained block).mp district
    have yes := computes _ ⟨candidate, listed, rfl⟩
    rw [← same]
    exact (firstAvailable_spec table sameGraph vertices covers experimentIDs complete experiments candidate).mp yes
  · rintro available _ ⟨candidate, listed, rfl⟩
    have actual := (districtLists_spec table vertices covers retained (asSet candidate)).mpr ⟨candidate, listed, rfl⟩
    rw [sameGraph] at actual
    exact (firstAvailable_spec table sameGraph vertices covers experimentIDs complete experiments candidate).mpr
      (available _ actual)

/-- The exact source index in the returned list supplies an accepting trace
for the returned district. -/
theorem districtSources_selected_trace (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ v, v ∈ vertices) (retained : List V)
    (experimentIDs : List Experiment) (experiments : Experiment → List V) (block : List V) (q : Experiment)
    (listed : (block, some q) ∈ districtSources table vertices retained experimentIDs experiments) :
    District (ambient graph bidirected) (asSet retained) (asSet block) ∧
      q ∈ experimentIDs ∧ (∀ x ∈ block, x ∈ experiments q) ∧ ∃ reductions,
        IdentifyTrace.Run (ambient graph bidirected) (asSet (experiments q)) (asSet block) true reductions := by
  obtain ⟨candidate, found, matchFound⟩ := List.mem_map.mp listed
  have sameBlock : candidate = block := congrArg Prod.fst matchFound
  subst candidate
  have selection := congrArg Prod.snd matchFound
  have chosen := firstAvailable_some_has_trace table sameGraph vertices covers experimentIDs experiments block selection
  have actual := (districtLists_spec table vertices covers retained (asSet block)).mpr ⟨block, found, rfl⟩
  exact ⟨sameGraph ▸ actual, chosen⟩

#print axioms districtLists_spec
#print axioms allDistrictsAvailable_spec
#print axioms districtSources_selected_trace

end CtfLean.ExecutableRetainedDistricts
