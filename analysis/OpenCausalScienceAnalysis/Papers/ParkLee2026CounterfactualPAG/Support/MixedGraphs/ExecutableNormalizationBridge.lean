import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableNormalization
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableNodeCopies
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalTermDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedComponentAtoms

/-! The executable normalizer and copy test use the same typed term DAG
as the structural statements in the unconditional proof. -/

namespace CtfLean.ExecutableCongruence

open WorldTerms Congruence NormalizedComponentAtoms CanonicalTermDAG

universe u v

variable {V : Type u} {Value : V → Type v} {graph : Graph V}
variable [DecidableEq V] [∀ x, DecidableEq (Value x)] [Fintype V]
variable (parents : Parents graph)
variable (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
variable (atoms : List (TermAtom Value graph))

local notation "Canonical" => blockAtoms atoms (fun _ => True)

theorem normalizeEvent_eq_some_mem_iff
    {normal : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some normal) (atom : TermAtom Value graph) :
    atom ∈ normal ↔ atom ∈ Canonical := by
  have consistent : ¬ Inconsistent atoms := by
    intro impossible
    have contradiction := output.symm.trans ((normalizeEvent_none_iff parents complete atoms).mpr impossible)
    cases contradiction
  rw [normalizeEvent_mem_iff parents complete atoms consistent output,
    mem_blockAtoms atoms consistent]
  simp only [true_and]

theorem normalizeEvent_eq_some_nil_iff
    {normal : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some normal) :
    normal = [] ↔ Canonical = [] := by
  constructor
  · intro empty
    cases result : Canonical with
    | nil => rfl
    | cons atom rest =>
      have contained : atom ∈ Canonical := result ▸ List.mem_cons_self ..
      have actual := (normalizeEvent_eq_some_mem_iff parents complete atoms output atom).mpr contained
      rw [empty] at actual
      cases actual
  · intro empty
    cases normal with
    | nil => rfl
    | cons atom rest =>
      have actual := (normalizeEvent_eq_some_mem_iff parents complete atoms output atom).mp
        (List.mem_cons_self (a := atom) (l := rest))
      rw [empty] at actual
      cases actual

omit [DecidableEq V] [∀ x, DecidableEq (Value x)] [Fintype V] in
private theorem appears_congr {left right : List (TermAtom Value graph)}
    (same : ∀ atom, atom ∈ left ↔ atom ∈ right) {x : V} (term : Term Value graph x) :
    Appears left term ↔ Appears right term :=
  ⟨fun ⟨atom, member, below⟩ => ⟨atom, (same atom).mp member, below⟩,
    fun ⟨atom, member, below⟩ => ⟨atom, (same atom).mpr member, below⟩⟩

/-- The executable copy test is exactly the first negative branch of the
structural theorem, on the actual output of executable normalization. -/
theorem normalizeEvent_detects_mechanism_copies
    {normal : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some normal) :
    hasMechanismCopies parents complete normal = true ↔ ¬ OneNodePerVariable Canonical := by
  classical
  have same {x : V} (term : Term Value graph x) : Appears normal term ↔ Appears Canonical term :=
    appears_congr (normalizeEvent_eq_some_mem_iff parents complete atoms output) term
  rw [hasMechanismCopies_iff]
  constructor
  · rintro ⟨x, left, right, different, leftOccurs, rightOccurs⟩ unique
    exact different (unique x left right ((same _).mp leftOccurs) ((same _).mp rightOccurs))
  · intro repeated
    by_contra noPair
    apply repeated
    intro x left right leftOccurs rightOccurs
    by_contra different
    exact noPair ⟨x, left, right, different, (same _).mpr leftOccurs, (same _).mpr rightOccurs⟩

#print axioms normalizeEvent_eq_some_mem_iff
#print axioms normalizeEvent_eq_some_nil_iff
#print axioms normalizeEvent_detects_mechanism_copies

end CtfLean.ExecutableCongruence
