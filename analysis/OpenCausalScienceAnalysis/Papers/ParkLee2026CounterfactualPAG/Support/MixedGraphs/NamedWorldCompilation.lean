import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonCongruence

/-! Instantiating the names of a hard/natural world list commutes with
the structural-term compilation of its original equality conjunction. -/

namespace CtfLean.NamedWorldCompilation

open WorldTerms DomainExtension ComparisonCongruence

universe u v w

variable {V : Type u} {Name : V → Type v} {Value : V → Type w}
variable {graph : Graph V} {n : Nat}

def renamePlan (names : ∀ x, Name x → Value x) (plan : WorldPlan Name n) : WorldPlan Value n :=
  fun world x =>
    match plan world x with
    | .unassigned => .unassigned
    | .hard value => .hard (names x value)
    | .natural source earlier => .natural source earlier

def renameWorldAtom (names : ∀ x, Name x → Value x) (atom : WorldAtom Name n) : WorldAtom Value n :=
  ⟨atom.world, atom.var, names atom.var atom.value⟩

theorem compile_renamePlan (names : ∀ x, Name x → Value x) (plan : WorldPlan Name n)
    (world : Fin n) (x : V) :
    compile graph (renamePlan names plan) world x = mapTerm names (compile graph plan world x) := by
  rw [compile.eq_def graph (renamePlan names plan) world x, compile.eq_def graph plan world x]
  cases h : plan world x with
  | unassigned =>
    simp only [renamePlan, h, mapTerm]
    apply congrArg (Term.mechanism x)
    funext p edge
    exact compile_renamePlan names plan world p
  | hard _ =>
    simp only [renamePlan, h, mapTerm]
  | natural source earlier =>
    simp only [renamePlan, h]
    exact compile_renamePlan names plan source x
termination_by (world.val, graph.rank x)
decreasing_by
  · exact Prod.Lex.right _ (graph.parentBefore edge)
  · exact Prod.Lex.left _ _ earlier

theorem compile_renameWorldAtom (names : ∀ x, Name x → Value x)
    (plan : WorldPlan Name n) (atom : WorldAtom Name n) :
    compileAtom graph (renamePlan names plan) (renameWorldAtom names atom) =
      renameAtom names (compileAtom graph plan atom) := by
  unfold compileAtom renameWorldAtom renameAtom
  dsimp only
  rw [compile_renamePlan]

theorem compile_renameWorldEvent (names : ∀ x, Name x → Value x)
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n)) :
    ((atoms.map (renameWorldAtom names)).map (compileAtom graph (renamePlan names plan))) =
      ((atoms.map (compileAtom graph plan)).map (renameAtom names)) := by
  simp only [List.map_map, Function.comp_def, compile_renameWorldAtom]

#print axioms compile_renameWorldEvent

end CtfLean.NamedWorldCompilation
