import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRepeatedRows
import Batteries.Tactic.OpenPrivate

/-! Forced-value substitution may split an ancestor into a separate
retained equation, but it does not delete the mechanism from the union
of all normalized equations. -/
namespace CtfLean.PAGUnnestedNormalizationSupport

open WorldTerms Congruence NormalizedComponentAtoms TaggedNormalizedSupport CanonicalTermDAG
open private uses_mechanism_subterm subterm_preserves_mechanism from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRepeatedRows

variable {V : Type} [Fintype V] {Value : V → Type} {graph : Graph V}
variable {atoms : List (TermAtom Value graph)}

omit [Fintype V] in
private theorem below_appears {x y : V} {root : Term Value graph x} {child : Term Value graph y}
    (below : Subterm root child) (present : Appears atoms root) : Appears atoms child := by
  have trans {v : V} {whole : Term Value graph v} (above : Subterm whole root) : Subterm whole child := by
    clear present
    induction above with
    | root => exact below
    | argument p edge _ ih => exact .argument p edge (ih below)
  obtain ⟨atom,inList,occurrence⟩ := present
  exact ⟨atom,inList,occurrence.imp trans trans⟩

omit [Fintype V] in
private theorem uses_of_appears {x z : V} {term : Term Value graph x}
    (present : Appears atoms term) (used : UsesMechanism z term) :
    HasNode atoms z := by
  obtain ⟨args,below⟩ := uses_mechanism_subterm term used
  exact ⟨args,below_appears below present⟩

omit [Fintype V] in
private theorem appears_of_has_node {z : V} (kept : HasNode atoms z) :
    ∃ atom ∈ atoms, UsesMechanism z atom.term := by
  obtain ⟨_,atom,mem,below | impossible⟩ := kept
  · exact ⟨atom,mem,subterm_preserves_mechanism below (.inl rfl)⟩
  · cases impossible

private theorem used_appears_after_forcing (consistent : ¬ Inconsistent atoms)
    {x z : V} (term : Term Value graph x) (present : Appears atoms term) (used : UsesMechanism z term) :
    UsesMechanism z (replaceForced (chooseForcedValue atoms) term) ∨
      HasNode (blockAtoms atoms (fun _ => True)) z := by
  induction term with
  | constant => exact used.elim
  | mechanism x args ih =>
    have keepsSome : UsesMechanism z (normalizeProper (chooseForcedValue atoms) (.mechanism x args)) ∨
        HasNode (blockAtoms atoms (fun _ => True)) z := by
      rcases used with same | ⟨p,edge,sub⟩
      · exact .inl (.inl same)
      · rcases ih p edge (below_appears (.argument p edge (.root _)) present) sub with preserved | separate
        · exact .inl (.inr ⟨p,edge,preserved⟩)
        · exact .inr separate
    cases forced : chooseForcedValue atoms (.mechanism x args) with
    | none =>
      rw [replaceForced,forced]
      exact keepsSome
    | some a =>
      right
      let retained : TermAtom Value graph :=
        ⟨x,normalizeProper (chooseForcedValue atoms) (.mechanism x args),a⟩
      have included : retained ∈ blockAtoms atoms (fun _ => True) :=
        (mem_blockAtoms atoms consistent _ retained).mpr ⟨x,args,a,trivial,forced,rfl⟩
      exact keepsSome.elim (fun before => uses_of_appears ⟨retained,included,.inl (.root _)⟩ before) id

omit [Fintype V] in
private theorem replacement_creates_no_mechanism (selected : ForcedValue Value graph)
    {x z : V} (term : Term Value graph x) :
    UsesMechanism z (replaceForced selected term) → UsesMechanism z term := by
  induction term with
  | constant => exact id
  | mechanism x args ih =>
    rw [replaceForced]
    split
    · exact nofun
    · rintro (same | ⟨p,edge,below⟩)
      · exact .inl same
      · exact .inr ⟨p,edge,ih p edge below⟩

theorem normalized_support_eq_original_support (consistent : ¬ Inconsistent atoms) (z : V) :
    HasNode (blockAtoms atoms (fun _ => True)) z ↔ HasNode atoms z := by
  constructor
  · intro normal
    obtain ⟨record,used,mechanism⟩ := appears_of_has_node normal
    obtain ⟨x,args,a,_,forced,rfl⟩ := (mem_blockAtoms atoms consistent (fun _ => True) record).mp used
    have original := (derives_appears ((chooseForcedValue_correct consistent _ _).mp forced)).1
    apply uses_of_appears original
    rcases mechanism with aligned | ⟨p,edge,appears⟩
    · exact .inl aligned
    · exact .inr ⟨p,edge,replacement_creates_no_mechanism _ _ appears⟩
  · intro original
    obtain ⟨record,inList,used⟩ := appears_of_has_node original
    cases kind : record.term with
    | constant x a => simp only [kind,UsesMechanism] at used
    | mechanism x args =>
      have selected := (chooseForcedValue_correct consistent record.term record.value).mpr (.hypothesis record inList)
      let retained : TermAtom Value graph :=
        ⟨record.var,normalizeProper (chooseForcedValue atoms) record.term,record.value⟩
      have present : retained ∈ blockAtoms atoms (fun _ => True) := by
        apply (mem_blockAtoms atoms consistent _ retained).mpr
        exact ⟨record.var,args,record.value,trivial,kind ▸ selected,by simp only [retained,kind]⟩
      have root : Appears (blockAtoms atoms (fun _ => True)) retained.term :=
        ⟨retained,present,.inl (.root _)⟩
      rw [kind] at used
      rcases used with equal | ⟨p,edge,child⟩
      · apply uses_of_appears root
        simpa only [retained,kind,normalizeProper,UsesMechanism] using Or.inl equal
      · have origin : Appears atoms (args p edge) :=
          ⟨record,inList,.inl (kind.symm ▸ .argument p edge (.root _))⟩
        rcases used_appears_after_forcing consistent _ origin child with still | separate
        · apply uses_of_appears root
          simp only [retained,kind,normalizeProper,UsesMechanism]
          exact .inr ⟨p,edge,still⟩
        · exact separate

#print axioms normalized_support_eq_original_support

end CtfLean.PAGUnnestedNormalizationSupport
