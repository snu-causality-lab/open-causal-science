module
public import OpenCausalScience.Papers.CorreaLeeBareinboim2021.SourceKernels

/-! # Source-by-district assembly for gID

Kivva, Mokhtarian, Etesami and Kiyavash (2022), Algorithm 2.
The target ancestral districts and one vertex in each district
are supplied. Each source declares its free set. The procedure
selects an admissible source, extracts its relevant c-factor,
and runs the local Identify plan. The input source and the
returned factor have different free sets.

Source: https://proceedings.mlr.press/v180/kivva22a/kivva22a.pdf#page=7
-/

namespace OpenCausalScience.Papers.KivvaEtAl2022.SourceAssembly

open TianPearl2003.IdentifyRecurrence TianPearl2003.IdentifyCorrectness
open Tian2004.IntrinsicIdentify
open CorreaLeeBareinboim2021.SourceKernels

@[expose] public section

variable {n : Nat} {K : Type}

structure DistrictRequest (n : Nat) where
  vertices : Vertices n
  root : Fin n

/-- Start with exactly the available source kernel. Extract the
component containing the target before running the local plan. -/
def recoverDistrict {G : MixedGraph n} (ops : KernelOperations G K)
    (sources : List (Vertices n)) (request : DistrictRequest n) : Option K := do
  let source ← findSource G request.vertices request.root sources
  let component := district G source request.root
  run ops (identifyPlan G request.vertices request.root component)
    (ops.extract source component (ops.kernel source))

theorem recover_district_eq {G : MixedGraph n} (ops : KernelOperations G K)
    (sources : List (Vertices n)) (request : DistrictRequest n) :
    recoverDistrict ops sources request =
      (findSource G request.vertices request.root sources).map (fun _ => ops.kernel request.vertices) := by
  unfold recoverDistrict
  cases found : findSource G request.vertices request.root sources with
  | none => rfl
  | some source =>
    simp only [Option.bind_eq_bind, Option.bind, Option.map_some]
    rw [ops.extract_district, selected_source_returns_kernel ops sources found]

theorem recover_district_iff {G : MixedGraph n} (ops : KernelOperations G K)
    (sources : List (Vertices n)) (request : DistrictRequest n)
    (rank : Fin n → Nat) (ranked : ∀ a b, G.edge a false b true = true → rank a < rank b)
    (rootIn : request.root ∈ request.vertices)
    (connected : Shpitser2023.FixedPointObstruction.DistrictConnected G request.vertices) :
    (recoverDistrict ops sources request).isSome = true ↔
      ∃ source ∈ sources, request.vertices ⊆ source ∧ SetReachable G source request.vertices := by
  rw [recover_district_eq, Option.isSome_map]
  exact find_source_iff sources rank ranked rootIn connected

def recoverDistricts {G : MixedGraph n} (ops : KernelOperations G K)
    (sources : List (Vertices n)) : List (DistrictRequest n) → Option (List K)
  | [] => some []
  | request :: rest => do
    let leading ← recoverDistrict ops sources request
    let remaining ← recoverDistricts ops sources rest
    pure (leading :: remaining)

/-- Execution returns precisely the list of target kernels if every
request has a source. A failure of this reference procedure alone
does not construct the positive countermodels for Theorem 1. -/
theorem recover_districts_eq {G : MixedGraph n} (ops : KernelOperations G K)
    (sources : List (Vertices n)) (requests : List (DistrictRequest n)) :
    recoverDistricts ops sources requests =
      if requests.all (fun r => (findSource G r.vertices r.root sources).isSome) then
        some (requests.map (fun r => ops.kernel r.vertices))
      else none := by
  induction requests with
  | nil => rfl
  | cons request rest ih =>
    simp only [recoverDistricts, recover_district_eq, ih]
    cases head : findSource G request.vertices request.root sources <;>
      cases tail : rest.all (fun r => (findSource G r.vertices r.root sources).isSome) <;>
      simp [head, tail]

/-- Evaluate the sum of products at a list of retained cells. This
list enumerates the summed coordinates with other coordinates fixed. -/
def sumDistrictProducts {A : Type} (cells : List A) (factors : List (A → Rat)) : Rat :=
  (cells.map fun a => (factors.map (· a)).prod).sum

theorem assemble_recovers_target_marginal {G : MixedGraph n} {A : Type}
    (ops : KernelOperations G (A → Rat)) (sources : List (Vertices n))
    (requests : List (DistrictRequest n))
    (allSupplied : requests.all (fun r => (findSource G r.vertices r.root sources).isSome))
    (cells : List A) (target : A → Rat)
    (factorization : ∀ a ∈ cells, target a = (requests.map fun r => ops.kernel r.vertices a).prod) :
    (recoverDistricts ops sources requests).map (sumDistrictProducts cells) =
      some (cells.map target).sum := by
  rw [recover_districts_eq, ite_eq_left allSupplied, Option.map_some]
  unfold sumDistrictProducts
  apply congrArg some
  apply congrArg List.sum
  apply List.map_congr_left
  intro a member
  rw [List.map_map]
  exact (factorization a member).symm

end

end OpenCausalScience.Papers.KivvaEtAl2022.SourceAssembly
