import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointTerminalCuts

namespace NPAdjustment.JointTerminalCuts

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.HiddenTerminalCuts
open NPAdjustment.OrdinaryProjectionAdapter (dag)
open NPAdjustment.JointFullGraphCharacterization (observedValid)
open NPAdjustment.JointOutcomeBoundary (roots)
open NPAdjustment.JointCanonicalAdjustment (completion has_valid_extension_iff_completion)
open NPAdjustment.SetEndpointAugmentation (closure)

variable {V : Type} {e : Rel V} {obs A : V → Prop} {y a : V}

/-- The full set available at any legal joint cut is itself valid. -/
theorem available_valid (ha : A a) (irrefl : ∀ v, ¬ e v v)
    (root : roots (dag e) A y y) {side : Term obs A y → Bool}
    (legal : (terminalProblem e A obs y a ha).hiddenCut side) :
    observedValid e obs A y ((terminalProblem e A obs y a ha).available side) := by
  let p := terminalProblem e A obs y a ha
  let h := backdoor e A y
  refine p.available_valid (baselineAnc := baselineAnc h A y) (anc := Ancestor h)
    (terminal_feasibility ha irrefl root) ?_ legal Ancestor.refl ?_ ?_
  · intro req containing
    obtain ⟨Z, valid, sub⟩ := containing
    have valid' := observed_valid_iff.mp valid
    have allowed : Subset req p.allowed := fun {_} m => valid'.1 (sub m)
    have comp := (has_valid_extension_iff_completion (dag h) A p.allowed req y root.1
      (no_allowed_outcome root) (fun _ h => no_allowed_treatment h) allowed).mp ⟨Z, valid', sub⟩
    have same : p.complete (baselineAnc h A y) (Ancestor h) req =
        completion (dag h) A y p.allowed req := by
      funext v
      apply propext
      constructor
      · rintro ⟨permit, base | ⟨u, member, path⟩⟩
        · obtain ⟨u, target, path⟩ := base
          exact ⟨permit, u, target.elim Or.inl (fun h => .inr (h.elim Or.inl False.elim)), path⟩
        · exact ⟨permit, u, .inr (.inr member), path⟩
      · rintro ⟨permit, u, ha | hy | member, path⟩
        · exact ⟨permit, .inl ⟨u, .inl ha, path⟩⟩
        · exact ⟨permit, .inl ⟨u, .inr (.inl hy), path⟩⟩
        · exact ⟨permit, .inr ⟨u, member, path⟩⟩
    rw [same]
    exact observed_valid_iff.mpr comp
  · intro q s t _ inBase edge
    have included : Subset (fun v => Ancestor h v q) (baselineAnc h A y) := by
      intro v path
      obtain ⟨u, target, onward⟩ := inBase
      exact ⟨u, target, ancestor_trans path onward⟩
    exact .inl (.step .refl (.inl ⟨moral_mono included edge.1, edge.2⟩))
  · intro _ _ _ _ _ _ ancestor edge
    exact ⟨moral_mono (fun {_} path => ancestor_trans path ancestor) edge.1, edge.2⟩

/-- Every observed valid design is contained in a cut-derived valid
design. In particular, every inclusion-maximal valid design occurs. -/
theorem exists_available_superset (ha : A a) (irrefl : ∀ v, ¬ e v v)
    (root : roots (dag e) A y y) {Z : V → Prop} (valid : observedValid e obs A y Z) :
    let p := terminalProblem e A obs y a ha
    ∃ side, p.hiddenCut side ∧ Subset Z (p.available side) ∧ observedValid e obs A y (p.available side) := by
  let p := terminalProblem e A obs y a ha
  obtain ⟨side, legal, sub⟩ :=
    (p.valid_containing_iff_hidden_cut (terminal_feasibility ha irrefl root)
        (observed_valid_iff.mp valid).1).mp ⟨Z, valid, fun {_} h => h⟩
  exact ⟨side, legal, sub, available_valid ha irrefl root legal⟩

theorem maximal_available (ha : A a) (irrefl : ∀ v, ¬ e v v)
    (root : roots (dag e) A y y) {Z : V → Prop} (valid : observedValid e obs A y Z)
    (maximal : ∀ W, observedValid e obs A y W → Subset Z W → Subset W Z) :
    let p := terminalProblem e A obs y a ha
    ∃ side, p.hiddenCut side ∧ p.available side = Z := by
  obtain ⟨side, legal, sub, good⟩ := exists_available_superset ha irrefl root valid
  exact ⟨side, legal, funext (fun _ => propext ⟨fun h => maximal _ good sub h, fun h => sub h⟩)⟩

end NPAdjustment.JointTerminalCuts

#print axioms NPAdjustment.JointTerminalCuts.available_valid
#print axioms NPAdjustment.JointTerminalCuts.maximal_available
