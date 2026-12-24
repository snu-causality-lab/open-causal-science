import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedAlphabet

/-! The retained normalized equations at any collection of roots are a
finite conjunction in the typed Evidence counterfactual term language. -/

namespace CtfLean.NormalizedComponentAtoms

open WorldTerms Congruence
open Congruence.QuotientModel (Carrier finite_carrier)

universe u v w
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var} {Exo : Type w}
variable (atoms : List (TermAtom Value graph))

private noncomputable def normalizedAtomFor
    (selected : ForcedValue Value graph) (includeRoot : Var → Prop) :
    {x : Var} → Term Value graph x → Option (TermAtom Value graph)
  | _, .constant _ _ => none
  | _, .mechanism x args =>
      open Classical in
      if includeRoot x then
        (selected (.mechanism x args)).map
          (fun a => ⟨x, normalizeProper selected (.mechanism x args), a⟩)
      else none

variable [Fintype Var]

private theorem carrier_cover (x : Var) :
    ∃ terms : List (Carrier atoms x), ∀ term, term ∈ terms :=
  finite_carrier atoms Finset.univ.toList (fun p => Finset.mem_toList.mpr (Finset.mem_univ p)) x

noncomputable def blockAtoms (includeRoot : Var → Prop) : List (TermAtom Value graph) :=
  Finset.univ.toList.flatMap fun x =>
    (Classical.choose (carrier_cover atoms x)).filterMap fun term =>
      normalizedAtomFor (chooseForcedValue atoms) includeRoot term.val

theorem mem_blockAtoms (consistent : ¬ Inconsistent atoms)
    (includeRoot : Var → Prop) (atom : TermAtom Value graph) :
    atom ∈ blockAtoms atoms includeRoot ↔
      ∃ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
        includeRoot x ∧ chooseForcedValue atoms (.mechanism x args) = some a ∧
        (⟨x, normalizeProper (chooseForcedValue atoms) (.mechanism x args), a⟩ :
          TermAtom Value graph) = atom := by
  classical
  constructor
  · intro member
    obtain ⟨x, _, found⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨term, present⟩, _, output⟩ := List.mem_filterMap.mp found
    cases term with
    | constant x b => simp [normalizedAtomFor] at output
    | mechanism x args =>
      by_cases included : includeRoot x
      · simp only [normalizedAtomFor, ite_eq_left included] at output
        cases value : chooseForcedValue atoms (.mechanism x args) with
        | none => simp [value] at output
        | some a =>
          rw [value, Option.map_some] at output
          exact ⟨x, args, a, included, value, Option.some.inj output⟩
      · simp [normalizedAtomFor, included] at output
  · rintro ⟨x, args, a, included, value, rfl⟩
    have derived := (chooseForcedValue_correct consistent (.mechanism x args) a).mp value
    let term : Carrier atoms x := ⟨.mechanism x args, (derives_appears derived).1⟩
    refine List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), ?_⟩
    refine List.mem_filterMap.mpr ⟨term, Classical.choose_spec (carrier_cover atoms x) term, ?_⟩
    simp only [term, normalizedAtomFor, ite_eq_left included, value, Option.map_some]

theorem blockAtoms_holds_iff (consistent : ¬ Inconsistent atoms)
    (includeRoot : Var → Prop) (model : Model Value Exo graph) (state : Exo) :
    termEventHolds model state (blockAtoms atoms includeRoot) ↔
      ∀ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
        includeRoot x → chooseForcedValue atoms (.mechanism x args) = some a →
        (normalizeProper (chooseForcedValue atoms) (.mechanism x args)).eval model state = a := by
  constructor
  · intro holds x args a included forced
    let atom : TermAtom Value graph := ⟨x, normalizeProper (chooseForcedValue atoms) (.mechanism x args), a⟩
    exact holds atom ((mem_blockAtoms atoms consistent includeRoot atom).mpr
      ⟨x, args, a, included, forced, rfl⟩)
  · intro holds atom member
    obtain ⟨x, args, a, included, forced, rfl⟩ :=
      (mem_blockAtoms atoms consistent includeRoot atom).mp member
    exact holds x args a included forced

#print axioms mem_blockAtoms
#print axioms blockAtoms_holds_iff

end CtfLean.NormalizedComponentAtoms
