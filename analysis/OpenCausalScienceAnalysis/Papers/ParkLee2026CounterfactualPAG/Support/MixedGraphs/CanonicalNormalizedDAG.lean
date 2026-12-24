import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalTermDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedComponentAtoms
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedNormalization

/-! Normalization supplies the mechanism heads and unique queried values
needed by the canonical one-node-per-variable DAG. -/

namespace CtfLean.CanonicalNormalizedDAG

open WorldTerms Congruence DomainExtension TermDAGEvaluation RecordTermEmbedding
open CanonicalTermDAG NormalizedComponentAtoms RenamedNormalization ComparisonCongruence
open Congruence.QuotientModel (namedValue namedValue_injective)

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V}
variable (atoms : List (TermAtom Value graph))

private theorem map_named_eq_translate {x : V} (term : Term Value graph x) :
    mapTerm (namedValue atoms) term = Congruence.QuotientModel.translate atoms term := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    simp only [mapTerm, Congruence.QuotientModel.translate]
    apply congrArg (Term.mechanism x)
    funext p edge
    exact ih p edge

private theorem quotient_accepts_renamed :
    termEventHolds (Congruence.QuotientModel.model atoms) () (atoms.map (renameAtom (namedValue atoms))) := by
  have same : renameAtom (namedValue atoms) = Congruence.QuotientModel.translateAtom atoms := by
    funext atom
    simp only [renameAtom, Congruence.QuotientModel.translateAtom, map_named_eq_translate]
  rw [same]
  exact Congruence.QuotientModel.translated_event_holds atoms

variable [Fintype V]

local notation "Normal" => blockAtoms atoms (fun _ => True)

theorem normalized_heads (consistent : ¬ Inconsistent atoms) : AtomsAreMechanisms Normal := by
  intro atom present
  obtain ⟨x, args, a, _, _, rfl⟩ := (mem_blockAtoms atoms consistent _ atom).mp present
  exact ⟨fun p edge => replaceForced (chooseForcedValue atoms) (args p edge), rfl⟩

private theorem normalized_name_occurs (consistent : ¬ Inconsistent atoms)
    {atom : TermAtom Value graph} (present : atom ∈ Normal) :
    Appears atoms (.constant atom.var atom.value) := by
  obtain ⟨x, args, a, _, forced, rfl⟩ := (mem_blockAtoms atoms consistent _ atom).mp present
  exact (derives_appears ((chooseForcedValue_correct consistent (.mechanism x args) a).mp forced)).2

theorem normalized_outputs_agree (consistent : ¬ Inconsistent atoms) : OutputsAgree Normal := by
  let model := Congruence.QuotientModel.model atoms
  let selected : ForcedValue Value graph := chooseForcedValue atoms
  have normalized :=
    (renamed_normalized_event_iff (namedValue atoms) model () selected consistent
      (chooseForcedValue_correct consistent)).mp (quotient_accepts_renamed atoms)
  have holdsName (atom : TermAtom Value graph) (present : atom ∈ Normal) :
      (mapTerm (namedValue atoms) atom.term).eval model () = namedValue atoms atom.var atom.value := by
    obtain ⟨x, args, a, _, forced, rfl⟩ := (mem_blockAtoms atoms consistent _ atom).mp present
    exact normalized x args a forced
  intro x term a b first second
  exact namedValue_injective atoms consistent
    (normalized_name_occurs atoms consistent first) (normalized_name_occurs atoms consistent second)
    ((holdsName ⟨x, term, a⟩ first).symm.trans (holdsName ⟨x, term, b⟩ second))

/-- For the exact normalized conjunction and a unique mechanism term per
variable, the canonical DAG represents the conjunction and every node is
ancestral to a queried node. -/
theorem normalized_canonical_dag (consistent : ¬ Inconsistent atoms)
    (unique : OneNodePerVariable Normal) :
    Represents (canonical Normal) Normal ∧
      ∀ x (present : HasNode Normal x), ReachesQuery (canonical Normal) x present :=
  ⟨canonical_represents Normal unique (normalized_heads atoms consistent) (normalized_outputs_agree atoms consistent),
    canonical_all_nodes_reach_query Normal unique (normalized_heads atoms consistent)
      (normalized_outputs_agree atoms consistent)⟩

#print axioms normalized_outputs_agree
#print axioms normalized_canonical_dag

end CtfLean.CanonicalNormalizedDAG
