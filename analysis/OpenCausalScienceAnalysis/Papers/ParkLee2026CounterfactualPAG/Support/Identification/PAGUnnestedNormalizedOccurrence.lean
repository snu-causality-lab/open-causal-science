import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizationSupport
import Batteries.Tactic.OpenPrivate

/-! A particular raw mechanism occurrence survives as a normalized
row. When an intermediate response is substituted by a name, its
defining row provides a separate normalized occurrence. -/
namespace CtfLean.PAGUnnestedNormalizedOccurrence

open WorldTerms Congruence NormalizedComponentAtoms CanonicalTermDAG
open private below_appears from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizationSupport

variable {V : Type} [Fintype V] {Value : V → Type} {graph : Graph V}
variable {atoms : List (TermAtom Value graph)}

private theorem selected_row_appears (consistent : ¬ Inconsistent atoms) {x : V}
    {args : (p : V) → graph.parent p x → Term Value graph p} {a : Value x}
    (forced : chooseForcedValue atoms (.mechanism x args) = some a) :
    Appears (blockAtoms atoms (fun _ => True)) (normalizeProper (chooseForcedValue atoms) (.mechanism x args)) := by
  let row : TermAtom Value graph := ⟨x,normalizeProper (chooseForcedValue atoms) (.mechanism x args),a⟩
  exact ⟨row,(mem_blockAtoms atoms consistent _ row).mpr ⟨x,args,a,trivial,forced,rfl⟩,.inl (.root _)⟩

private theorem occurs_below_or_as_selected_row (consistent : ¬ Inconsistent atoms)
    {x y : V} {root : Term Value graph x} {child : Term Value graph y} (below : Subterm root child) :
    Subterm (normalizeProper (chooseForcedValue atoms) root) (normalizeProper (chooseForcedValue atoms) child) ∨
      Appears (blockAtoms atoms (fun _ => True)) (normalizeProper (chooseForcedValue atoms) child) := by
  induction below with
  | root => exact .inl (.root _)
  | @argument x y args p edge child lower ih =>
    rcases ih with inside | separate
    · cases kind : args p edge with
      | constant q a =>
        have same : replaceForced (chooseForcedValue atoms) (args p edge) =
            normalizeProper (chooseForcedValue atoms) (args p edge) := by rw [kind]; rfl
        exact .inl (.argument p edge (same.symm ▸ inside))
      | mechanism q inputs =>
        cases forced : chooseForcedValue atoms (.mechanism p inputs) with
        | none =>
          have same : replaceForced (chooseForcedValue atoms) (args p edge) =
              normalizeProper (chooseForcedValue atoms) (args p edge) := by
            rw [kind,replaceForced,forced,normalizeProper]
          exact .inl (.argument p edge (same.symm ▸ inside))
        | some a =>
          have root : Appears (blockAtoms atoms (fun _ => True))
              (normalizeProper (chooseForcedValue atoms) (args p edge)) := by
            rw [kind]
            exact selected_row_appears consistent forced
          exact .inr (below_appears inside root)
    · exact .inr separate

theorem normalized_mechanism_occurrence (consistent : ¬ Inconsistent atoms) {x : V}
    {args : (p : V) → graph.parent p x → Term Value graph p}
    (present : Appears atoms (.mechanism x args)) :
    Appears (blockAtoms atoms (fun _ => True))
      (.mechanism x (fun p edge => replaceForced (chooseForcedValue atoms) (args p edge))) := by
  obtain ⟨record,member,descends | impossible⟩ := present
  · cases kind : record.term with
    | constant q a =>
      rw [kind] at descends
      cases descends
    | mechanism q originalArgs =>
      have forced : chooseForcedValue atoms (.mechanism record.var originalArgs) = some record.value := by
        rw [← kind]
        exact (chooseForcedValue_correct consistent record.term record.value).mpr (.hypothesis record member)
      rcases occurs_below_or_as_selected_row consistent descends with same | another
      · have root := selected_row_appears consistent forced
        rw [kind] at same
        exact below_appears same root
      · exact another
  · cases impossible

#print axioms normalized_mechanism_occurrence

end CtfLean.PAGUnnestedNormalizedOccurrence
