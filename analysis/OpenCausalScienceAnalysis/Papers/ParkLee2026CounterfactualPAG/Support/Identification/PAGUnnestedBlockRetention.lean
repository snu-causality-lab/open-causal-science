import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNamedRefinement

/-! Retain the queried blocks and the blocks defining their free inputs.
Named inputs retain their original queried equation through provenance.
A retained block has a raw representative with a route to an original atom. -/
namespace CtfLean.PAGUnnestedBlockRetention

open WorldTerms IntrinsicSinks
open PAGParallelSharedBlocks (Available Blocks resolveInput)
open PAGParallelQuotientSupport (Copy rawEdge)
open PAGUnnestedNamedRefinement

universe v
variable {V : Type} {Value : V → Type v} {n : Nat}
variable {plan : WorldPlan Value n} {B : V → Type v}
variable {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B} {possible : V → V → Prop}

inductive Retained (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (possible : V → V → Prop) : (x : V) → B x → Prop
  | queried {x b a} : NamedAt atoms blocks x b a → Retained atoms blocks possible x b
  | freeInput {x p b} (copy : Available plan x) :
      Retained atoms blocks possible x (blocks x copy) → possible p x →
      inputSignature atoms blocks copy.val p = .inr b → Retained atoms blocks possible p b

theorem retained_has_copy {x : V} {b : B x} (kept : Retained atoms blocks possible x b) :
    ∃ copy : Available plan x, blocks x copy = b := by
  cases kept with
  | queried witness =>
    obtain ⟨copy,label,_⟩ := witness
    exact ⟨copy,label⟩
  | freeInput copy kept edge free =>
    obtain ⟨source,_,label⟩ := free_input_provenance free
    exact ⟨source,label⟩

noncomputable def representative {x : V} {b : B x} (kept : Retained atoms blocks possible x b) :
    Available plan x :=
  Classical.choose (retained_has_copy kept)

theorem representative_block {x : V} {b : B x} (kept : Retained atoms blocks possible x b) :
    blocks x (representative kept) = b :=
  Classical.choose_spec (retained_has_copy kept)

theorem original_atom_retained {x : V} (copy : Available plan x) {a : Value x}
    (member : (⟨copy.val,x,a⟩ : WorldAtom Value n) ∈ atoms) :
    Retained atoms blocks possible x (blocks x copy) :=
  .queried ⟨copy,rfl,member⟩

/-- Free parents stay by closure. A substituted named parent stays
because the matching original atom is still among the constraints. -/
theorem natural_parent_retained {x p : V} (copy : Available plan x) (parent : Available plan p)
    (kept : Retained atoms blocks possible x (blocks x copy)) (edge : possible p x)
    (origin : resolveInput plan copy.val p = .inr parent) :
    Retained atoms blocks possible p (blocks p parent) := by
  cases output : outputLabel atoms blocks p (blocks p parent) with
  | inl a => exact .queried (named_output_provenance output)
  | inr b =>
    have eq := (free_output_identity output).1
    exact Retained.freeInput copy kept edge (by simpa only [inputSignature,origin,output] using congrArg Sum.inr eq.symm)

theorem retained_has_original_route (stable : StableSignatures atoms blocks possible)
    {x : V} {b : B x} (kept : Retained atoms blocks possible x b) :
    ∃ (source : Available plan x) (target : Copy plan) (value : Value target.1),
      blocks x source = b ∧ (⟨target.2.val,target.1,value⟩ : WorldAtom Value n) ∈ atoms ∧
        Walk (rawEdge possible) (⟨x,source⟩ : Copy plan) target := by
  induction kept with
  | queried witness =>
    rename_i x b a
    obtain ⟨copy,label,member⟩ := witness
    exact ⟨copy,⟨x,copy⟩,a,label,member,.refl _⟩
  | freeInput copy kept edge free ih =>
    rename_i x p b
    obtain ⟨other,target,value,same,member,route⟩ := ih
    have sameInput := stable x copy other same.symm p edge
    obtain ⟨parent,origin,label⟩ := free_input_provenance (sameInput.symm.trans free)
    have first : rawEdge possible (⟨p,parent⟩ : Copy plan) ⟨x,other⟩ := ⟨edge,origin⟩
    exact ⟨parent,target,value,label,member,((Walk.refl _).tail first).trans route⟩

private theorem hard_raw_route_same_world (worlds : Fin n → HardIntervention Value)
    {possible : V → V → Prop} {source target : Copy (hardPlan worlds)}
    (route : Walk (rawEdge possible) source target) : source.2.val = target.2.val := by
  induction route with
  | refl => rfl
  | tail _ edge earlier => exact earlier.trans (hard_plan_resolved_copy_same_world edge.2)

/-- In the hard-world case, the representative and its original atom
lie in the same world, without requiring an acyclic possible-parent graph. -/
theorem retained_hard_world_route (worlds : Fin n → HardIntervention Value)
    {atoms : List (WorldAtom Value n)} {B : V → Type v} {blocks : Blocks (hardPlan worlds) B}
    {possible : V → V → Prop} (stable : StableSignatures atoms blocks possible)
    {x : V} {b : B x} (kept : Retained atoms blocks possible x b) :
    ∃ (source : Available (hardPlan worlds) x) (target : Copy (hardPlan worlds)) (value : Value target.1),
      blocks x source = b ∧ (⟨target.2.val,target.1,value⟩ : WorldAtom Value n) ∈ atoms ∧
        Walk (rawEdge possible) (⟨x,source⟩ : Copy (hardPlan worlds)) target ∧ source.val = target.2.val := by
  obtain ⟨source,target,value,label,member,route⟩ := retained_has_original_route stable kept
  exact ⟨source,target,value,label,member,route,hard_raw_route_same_world worlds route⟩

theorem unmatched_hard_input_preserved (stable : StableSignatures atoms blocks possible)
    {x p : V} (first second : Available plan x) (same : blocks x first = blocks x second)
    (edge : possible p x) {a : Value p} (hard : resolveInput plan first.val p = .inl a)
    (unmatched : ∀ world, (⟨world,p,a⟩ : WorldAtom Value n) ∉ atoms) :
    resolveInput plan second.val p = .inl a := by
  have left : inputSignature atoms blocks first.val p = .inl a := by
    simp only [inputSignature,hard]
  rcases named_input_provenance ((stable x first second same p edge).symm.trans left) with
    exactHard | ⟨copy,_,source,_,member⟩
  · exact exactHard
  · exact (unmatched source.val member).elim

#print axioms natural_parent_retained
#print axioms retained_hard_world_route
#print axioms unmatched_hard_input_preserved

end CtfLean.PAGUnnestedBlockRetention
