import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedContextConflict
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedSelectedPcSources

/-! Locate the two disagreeing requirements in the exact prefix cover.
Different buckets give an original pc path with one selected source
per visited bucket, ready for the common compatible orientation. -/
namespace CtfLean.PAGUnnestedContextEndpoints

open WorldTerms BowDownward LatentProjection FiniteExogenous
open PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts PAGUnnestedContextConflict
open PAGRootedCompletion PAGSemanticCircleBuckets PAGStandardAugmentation
open PAGParallelPrefixPc PAGParallelPrefixMarginals PAGParallelBucketPcPaths PAGParallelPrefixCoverPaths
open PAGParallelSharedBlocks (Blocks)

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
variable {reference : Diagram V}

def AtRow (p x : V) (hx : x ∈ Scope reference atoms blocks) (term : Value p ⊕ B p) : Prop :=
  (∃ same : x = p, (same ▸ outputTerm x hx) = term) ∨
  (possibleParent reference p x ∧ ¬ CircleEdge reference p x ∧ inputTerm p x hx = term)

theorem required_term_locates_row {rank : BucketRank reference} {i : Nat} {p : V} {term : Value p ⊕ B p}
    (occurs : RequiredTerm reference atoms blocks rank i p term) :
    ∃ (x : V) (hx : x ∈ Scope reference atoms blocks),
      Cover reference (Scope reference atoms blocks) rank i x ∧ AtRow p x hx term := by
  cases occurs with
  | output hx cover => exact ⟨_,hx,cover,.inl ⟨rfl,rfl⟩⟩
  | input hx cover edge noncircle => exact ⟨_,hx,cover,.inr ⟨edge,noncircle,rfl⟩⟩

omit [Fintype V] in
private theorem possible_not_self (ref : BaseMAG reference) (p : V) : ¬ possibleParent reference p p := by
  rintro ⟨edge,_⟩
  exact edge.elim (fun e => ref.acyclic p p e (.refl _))
    (fun e => e.elim (fun a => ref.acyclic p p a (.refl _)) (fun paired => (ref.ancestral p p paired).1 (.refl _)))

theorem at_row_term_unique (ref : BaseMAG reference) {p x : V}
    (hx : x ∈ Scope reference atoms blocks) {first second : Value p ⊕ B p}
    (l : AtRow p x hx first) (r : AtRow p x hx second) : first = second := by
  rcases l with ⟨rfl,h⟩ | ⟨left,_,h⟩
  · rcases r with ⟨_,k⟩ | ⟨right,_,_⟩
    · exact h.symm.trans k
    · exact (possible_not_self ref x right).elim
  · rcases r with ⟨rfl,_⟩ | ⟨_,_,k⟩
    · exact (possible_not_self ref x left).elim
    · exact h.symm.trans k

theorem failed_context_has_two_distinct_rows
    (ref : BaseMAG reference) (unique : OnePerVariable atoms blocks (possibleParent reference))
    (rank : BucketRank reference) (count : Nat) (fallback : Valuation Value)
    (failed : ¬ ContextPass reference atoms blocks rank count) :
    ∃ (i : Nat) (p s t : V)
      (hs : s ∈ Scope reference atoms blocks) (ht : t ∈ Scope reference atoms blocks)
      (literal : Value p) (other : Value p ⊕ B p),
      i < count ∧ s ≠ t ∧ (.inl literal : Value p ⊕ B p) ≠ other ∧
      Cover reference (Scope reference atoms blocks) rank i s ∧ Cover reference (Scope reference atoms blocks) rank i t ∧
      AtRow p s hs (.inl literal) ∧ AtRow p t ht other := by
  obtain ⟨i,p,a,b,before,l,r,reject⟩ := failed_context_has_literal_conflict unique rank count fallback failed
  obtain ⟨s,hs,hcs,first⟩ := required_term_locates_row l
  obtain ⟨t,ht,hct,second⟩ := required_term_locates_row r
  have apart : s ≠ t := by
    intro eq
    subst t
    exact reject (at_row_term_unique ref hs first second)
  exact ⟨i,p,s,t,hs,ht,a,b,before,apart,reject,hcs,hct,first,second⟩

theorem same_bucket_conflict_must_be_two_external_inputs
    (marks : BucketMarks reference (bucketOf reference)) {p s t : V}
    (hs : s ∈ Scope reference atoms blocks) (ht : t ∈ Scope reference atoms blocks)
    (same : bucketOf reference s = bucketOf reference t) {u v : Value p ⊕ B p}
    (first : AtRow p s hs u) (second : AtRow p t ht v) (different : u ≠ v) :
    bucketOf reference p ≠ bucketOf reference s ∧
      possibleParent reference p s ∧ inputTerm p s hs ≠ inputTerm p t ht := by
  have cross {x : V} (e : possibleParent reference p x) (noncircle : ¬ CircleEdge reference p x) :
      bucketOf reference p ≠ bucketOf reference x := fun same => noncircle ⟨e.1,(marks p x e.1).mp same⟩
  rcases first with ⟨rfl,first⟩ | ⟨pToS,outS,first⟩
  · rcases second with ⟨rfl,second⟩ | ⟨pToT,outT,_⟩
    · exact (different (first.symm.trans second)).elim
    · exact (cross pToT outT same).elim
  · rcases second with ⟨rfl,_⟩ | ⟨_,_,second⟩
    · exact (cross pToS outS same.symm).elim
    · exact ⟨cross pToS outS,pToS,fun eq => different (first.symm.trans (eq.trans second))⟩

theorem different_buckets_in_prefix_cover_admit_selected_path
    (marks : BucketMarks reference (bucketOf reference))
    (uniform : UniformPcHead reference (bucketOf reference))
    (rank : BucketRank reference) (distinct : Function.Injective rank)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (i : Nat) {s t : V} (apart : bucketOf reference s ≠ bucketOf reference t)
    (left : Cover reference (Scope reference atoms blocks) rank i s)
    (right : Cover reference (Scope reference atoms blocks) rank i t) :
    ∃ middle, BucketPcPath reference (bucketOf reference)
      (· ∈ Prefix reference (Scope reference atoms blocks) rank (i + 1)) s false t false middle := by
  have levels (p x : V) (_ : p ∈ Scope reference atoms blocks) (_ : x ∈ Scope reference atoms blocks) :
      bucketOf reference p = bucketOf reference x ↔ rank (bucketOf reference p) = rank (bucketOf reference x) :=
    ⟨congrArg rank,fun eq => distinct eq⟩
  have topological (p x : V) (_ : p ∈ Scope reference atoms blocks) (_ : x ∈ Scope reference atoms blocks)
      (edge : possibleParent reference p x) : rank (bucketOf reference p) ≤ rank (bucketOf reference x) := by
    by_cases same : bucketOf reference p = bucketOf reference x
    · exact le_of_eq (congrArg rank same)
    · exact le_of_lt (order p x edge same)
  obtain ⟨_,path⟩ := prefix_cover_conflicts_have_single_pc_path uniform
    (Scope reference atoms blocks) (rank ∘ bucketOf reference) i levels topological apart left right
  exact pc_path_has_distinct_bucket_representatives marks uniform path apart

#print axioms failed_context_has_two_distinct_rows
#print axioms same_bucket_conflict_must_be_two_external_inputs
#print axioms different_buckets_in_prefix_cover_admit_selected_path

end CtfLean.PAGUnnestedContextEndpoints
