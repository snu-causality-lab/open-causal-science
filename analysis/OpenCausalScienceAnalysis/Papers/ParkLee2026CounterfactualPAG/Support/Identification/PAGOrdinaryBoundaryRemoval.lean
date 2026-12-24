import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryActualBucketRemoval

/-! The reverse-PTO graph argument for ordinary boundary extraction.
A suitable next bucket follows from the same original visibility marks
used in the manuscript's removal test. -/

namespace CtfLean.PAGOrdinaryBoundaryRemoval

open BowDownward LatentProjection LoyalMAGCompletion
open PAGRootedCompletion PAGParallelPrefixPc PAGOrdinaryActualBucketRemoval

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

def IsWhole (bucket : V → Bucket) (scope : Finset V) : Prop :=
  ∀ p q, p ∈ scope → bucket p = bucket q → q ∈ scope

def NoInvisibleIncoming (reference : Diagram V) (current keep : Finset V) : Prop :=
  ∀ p ∈ current, p ∉ keep → ∀ x ∈ keep, ¬ PcIncidence reference p false x true

private theorem reverse_adj {p x : V} (adjacent : GraphAdj reference p x) : GraphAdj reference x p :=
  adjacent.elim (fun h => .inr (.inl h))
    (fun h => h.elim Or.inl (fun spouse => .inr (.inr (spouse.elim Or.inr Or.inl))))

private theorem last_edge_from_outside {current keep : Finset V} {start stop : V} {a b : Bool}
    {middle : List V} (boundary : NoInvisibleIncoming reference current keep)
    (path : PcPath reference (· ∈ current) start a stop b middle)
    (active : start ∈ current) (outside : start ∉ keep) :
    ∃ p ∈ current, p ∉ keep ∧ PcIncidence reference p false stop false := by
  induction path with
  | single _ edge => exact ⟨_, active, outside, edge.1, edge.2.1, edge.2.2.1, nofun, nofun⟩
  | prepend _ _ _ edge activeMid _ ih =>
    exact ih activeMid (fun inside =>
      boundary _ active outside _ inside ⟨edge.1, edge.2.1, edge.2.2.1, nofun, edge.2.2.2.2⟩)

private theorem possible_back_to_outside {current keep : Finset V} {start stop : V}
    (boundary : NoInvisibleIncoming reference current keep)
    (path : PcRelated reference (· ∈ current) start stop)
    (outside : start ∉ keep) (inside : stop ∈ keep) :
    ∃ p ∈ current, p ∉ keep ∧ possibleParent reference stop p := by
  obtain ⟨starts, _, equal | ⟨_, actual⟩⟩ := path
  · exact (outside (equal ▸ inside)).elim
  obtain ⟨p, active, out, edge⟩ := last_edge_from_outside boundary actual starts outside
  refine ⟨p, active, out, reverse_adj edge.1, ?_⟩
  intro head
  exact boundary p active out stop inside ⟨edge.1, edge.2.1, edge.2.2.1, nofun, fun _ => head⟩

/-- The latest outside bucket passes the exact eligibility test.
If a child inside the target blocks removal, the last pc edge gives
a later outside bucket by two cross-bucket PTO inequalities. -/
theorem latest_outside_bucket_is_eligible [DecidableEq Bucket]
    (bucketRank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → bucketRank (bucket p) < bucketRank (bucket x))
    {current keep : Finset V} (whole : IsWhole bucket keep)
    (boundary : NoInvisibleIncoming reference current keep)
    {last : V} (lastOut : last ∉ keep)
    (latest : ∀ p ∈ current, p ∉ keep → bucketRank (bucket p) ≤ bucketRank (bucket last)) :
    Eligible reference current (current.filter (fun x => bucket x = bucket last)) := by
  classical
  intro source included child active outside edge related
  have bucketSource := (Finset.mem_filter.mp included).2
  have sourceOut (here : source ∈ keep) : False := lastOut (whole source last here bucketSource)
  have different : bucket source ≠ bucket child := by
    intro same
    exact outside (Finset.mem_filter.mpr ⟨active, same.symm.trans bucketSource⟩)
  have later : bucketRank (bucket last) < bucketRank (bucket child) :=
    bucketSource ▸ ptOrder source child edge different
  have inTarget : child ∈ keep := Classical.byContradiction
    (fun notTarget => Nat.not_lt_of_ge (latest child active notTarget) later)
  obtain ⟨p, activeP, outsideP, returns⟩ := possible_back_to_outside boundary related sourceOut inTarget
  have crosses : bucket child ≠ bucket p := fun eq => outsideP (whole child p inTarget eq)
  exact Nat.not_lt_of_ge (latest p activeP outsideP) (later.trans (ptOrder child p returns crosses))

inductive BucketRemovalPath (reference : Diagram V) (bucket : V → Bucket)
    (keep : Finset V) : Finset V → Prop where
  | done : BucketRemovalPath reference bucket keep keep
  | erase (current : Finset V) (vertex : V) [DecidableEq V] [DecidableEq Bucket] :
      vertex ∈ current →
      vertex ∉ keep →
      Eligible reference current (current.filter (fun x => bucket x = bucket vertex)) →
      BucketRemovalPath reference bucket keep
        (current \ current.filter (fun x => bucket x = bucket vertex)) →
      BucketRemovalPath reference bucket keep current

/-- Iteration of the same graphical criterion reaches the desired target
using only whole-bucket removals in the original graph. -/
theorem boundary_extraction_has_bucket_removal_path [DecidableEq V] [DecidableEq Bucket]
    (bucketRank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → bucketRank (bucket p) < bucketRank (bucket x))
    {current keep : Finset V} (subset : keep ⊆ current)
    (whole : IsWhole bucket keep) (boundary : NoInvisibleIncoming reference current keep) :
    BucketRemovalPath reference bucket keep current := by
  classical
  revert subset boundary
  refine Finset.strongInductionOn current ?_
  intro current ih subset boundary
  by_cases finished : current = keep
  · exact finished.symm ▸ .done
  let out := current \ keep
  have nonempty : out.Nonempty :=
    Finset.sdiff_nonempty.mpr fun allInside => finished (Finset.Subset.antisymm allInside subset)
  obtain ⟨v, ranked, maxRank⟩ := Finset.exists_max_image out (fun p => bucketRank (bucket p)) nonempty
  obtain ⟨active, external⟩ := Finset.mem_sdiff.mp ranked
  let erase := current.filter (fun x => bucket x = bucket v)
  let reduced := current \ erase
  have removingV : v ∈ erase := Finset.mem_filter.mpr ⟨active, rfl⟩
  have less : reduced ⊂ current :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun equal => (Finset.mem_sdiff.mp (equal.symm ▸ active)).2 removingV⟩
  have kept : keep ⊆ reduced := by
    intro p preserve
    refine Finset.mem_sdiff.mpr ⟨subset preserve, ?_⟩
    intro removed
    exact external (whole p v preserve (Finset.mem_filter.mp removed).2)
  have reducedBoundary : NoInvisibleIncoming reference reduced keep :=
    fun p active outside x inside => boundary p (Finset.mem_sdiff.mp active).1 outside x inside
  have eligible : Eligible reference current erase := by
    apply latest_outside_bucket_is_eligible bucketRank ptOrder whole boundary external
    exact fun p active outside => maxRank p (Finset.mem_sdiff.mpr ⟨active, outside⟩)
  exact .erase current v active external eligible (ih _ less kept reducedBoundary)

#print axioms latest_outside_bucket_is_eligible
#print axioms boundary_extraction_has_bucket_removal_path

end CtfLean.PAGOrdinaryBoundaryRemoval
