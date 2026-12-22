import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCutSearch

namespace NPAdjustment.JointHiddenCut

open CtfLean.BowDownward
open NPAdjustment.HiddenTerminalCuts NPAdjustment.JointTerminalCuts
open NPAdjustment.OrdinaryProjectionAdapter (projection)
open NPAdjustment.JointFullGraphCharacterization
open NPAdjustment.JointConditionI (passesII)
open scoped NPAdjustment.JointCutDecisions BigOperators

variable {V T : Type} {e : Rel V} {obs A : V → Prop} {y a : V}

/-- A cut is reconstructed from its free bits. Completeness requires
every legal cut to occur, while the baseline test discards invalid bits. -/
structure SideSpace (p : TerminalProblem T V) where
  Index : Type
  [finite : Fintype Index]
  [decidableIndex : DecidableEq Index]
  extend : (Index → Bool) → T → Bool
  covers : ∀ side, p.hiddenCut side → ∃ bits, extend bits = side

attribute [instance] SideSpace.finite SideSpace.decidableIndex

def trials {p : TerminalProblem T V} (bits : SideSpace p) : Finset (bits.Index → Bool) :=
  Finset.univ

theorem trials_card {p : TerminalProblem T V} (bits : SideSpace p) :
    (trials bits).card = 2 ^ Fintype.card bits.Index := by
  rw [trials, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

abbrev Hidden (obs : V → Prop) := {v : V // ¬ obs v}

private def restore [DecidableEq V] [DecidablePred obs] (bits : Hidden obs → Bool)
    (t : Term obs A y) : Bool :=
  if hv : ¬ obs t.val then bits ⟨t.val, hv⟩ else decide (t.val = y)

/-- The plain treatment-set search enumerates only the bits of hidden
vertices. Every treatment bit is forced by the baseline clique. -/
def standardSpace [Fintype V] [DecidableEq V] [DecidablePred obs]
    (ha : A a) (seenA : ∀ v, A v → obs v) (seenY : obs y) (notA : ¬ A y) :
    SideSpace (terminalProblem e A obs y a ha) where
  Index := Hidden obs
  extend := restore
  covers := by
    intro side legal
    refine ⟨fun u => side ⟨u.val, .inl u.property⟩, ?_⟩
    funext t
    rcases t with ⟨v, hidden | treated | atOutcome⟩
    · simp [restore, hidden]
    · have different : v ≠ y := fun eq => notA (eq ▸ treated)
      have bit := hiddenCut_treated ha legal v treated
      change side ⟨v, .inr (.inl treated)⟩ = false at bit
      simp [restore, seenA v treated, different, bit]
    · subst v
      have bit : side (endpoint obs A y) = true := legal.2.1
      simp [restore, seenY, bit]

theorem standardSpace_card [Fintype V] [DecidableEq V] [DecidablePred obs]
    (ha : A a) (seenA : ∀ v, A v → obs v) (seenY : obs y) (notA : ¬ A y) :
    (trials (standardSpace (e := e) ha seenA seenY notA)).card = 2 ^ Fintype.card (Hidden obs) :=
  trials_card _

section Executable

variable [Fintype V] [DecidableEq V] [DecidableRel e] [DecidablePred obs] [DecidablePred A]

def violationTrials (ha : A a) (bits : SideSpace (terminalProblem e A obs y a ha)) :
    Finset (bits.Index → Bool) :=
  let table := prepare (terminalProblem e A obs y a ha) (projection e obs)
  (trials bits).filter (fun b => (checkCut table (bits.extend b)).1 = true)

def findsViolationBool (ha : A a) (bits : SideSpace (terminalProblem e A obs y a ha)) : Bool :=
  decide ((violationTrials ha bits).Nonempty)

theorem findsViolationBool_iff (ha : A a) (bits : SideSpace (terminalProblem e A obs y a ha)) :
    findsViolationBool ha bits = true ↔ FindsViolation e obs A y a ha := by
  unfold findsViolationBool
  rw [decide_eq_true_eq]
  simp only [violationTrials, Finset.Nonempty, Finset.mem_filter, trials, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, h⟩
    exact ⟨bits.extend b, (checkCut_iff _ _ _).mp h⟩
  · rintro ⟨side, valid⟩
    obtain ⟨b, rfl⟩ := bits.covers side valid.1
    exact ⟨b, (checkCut_iff _ _ _).mpr valid⟩

/-- Total probe budget of the measured graph-table checks on this bit
space. Initial feasibility can skip this loop altogether. -/
def searchProbes (ha : A a) (bits : SideSpace (terminalProblem e A obs y a ha)) : ℕ :=
  let table := prepare (terminalProblem e A obs y a ha) (projection e obs)
  ∑ b ∈ trials bits, (checkCut table (bits.extend b)).2

theorem search_probes_le (ha : A a) (bits : SideSpace (terminalProblem e A obs y a ha)) :
    let n := Fintype.card V
    let t := Fintype.card (Term obs A y)
    searchProbes ha bits ≤
      2 ^ Fintype.card bits.Index * (2 + t * t + n * (t * t) + n * (n * n) + n * n) := by
  intro n t
  unfold searchProbes
  calc
    _ ≤ ∑ _ ∈ trials bits, (2 + t * t + n * (t * t) + n * (n * n) + n * n) :=
      Finset.sum_le_sum (fun _ _ => checkCut_probe_bound _ _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, trials_card]
      simp

abbrev asMask (Z : Finset V) : V → Prop := fun v => v ∈ Z

def candidateMask (e : Rel V) (obs A : V → Prop) (y : V)
    [DecidableRel e] [DecidablePred obs] [DecidablePred A] : Finset V :=
  Finset.univ.filter (Setup.rungeSet e obs A y)

theorem candidateMask_eq : asMask (candidateMask e obs A y) = Setup.rungeSet e obs A y := by
  funext v
  apply propext
  simp [candidateMask]

/-- The executable proper-path branch. Feasibility and Condition II
are tested before generating any hidden bit assignments. -/
def runProper (ha : A a) (bits : SideSpace (terminalProblem e A obs y a ha)) : Option (Finset V) :=
  let p := terminalProblem e A obs y a ha
  letI : DecidableRel p.baseline := cachedRelation (terminalProblem e A obs y a ha).baseline
  if Reach p.baseline p.outcome p.treatment then none
  else if passesII (projection e obs) A y then
    if findsViolationBool ha bits then none else some (candidateMask e obs A y)
  else none

theorem runProper_refines (ha : A a) (bits : SideSpace (terminalProblem e A obs y a ha)) :
    (runProper ha bits).map asMask = result e obs A y a ha := by
  classical
  let p := terminalProblem e A obs y a ha
  by_cases first : Reach p.baseline p.outcome p.treatment
  · have reject : ¬ Accepts e obs A y a ha := fun h => h.1 first
    simp [runProper, p, first, result, reject]
  · by_cases second : passesII (projection e obs) A y
    · by_cases found : findsViolationBool ha bits = true
      · have reject : ¬ Accepts e obs A y a ha := fun h => h.2.2 ((findsViolationBool_iff ha bits).mp found)
        simp [runProper, p, first, second, found, result, reject]
      · have accepted : Accepts e obs A y a ha := ⟨first, second, fun h => found ((findsViolationBool_iff ha bits).mpr h)⟩
        simp [runProper, p, first, second, found, result, accepted, candidateMask_eq]
    · have reject : ¬ Accepts e obs A y a ha := fun h => second h.2.1
      simp [runProper, p, first, second, result, reject]

end Executable

end NPAdjustment.JointHiddenCut

#print axioms NPAdjustment.JointHiddenCut.standardSpace_card
#print axioms NPAdjustment.JointHiddenCut.findsViolationBool_iff
#print axioms NPAdjustment.JointHiddenCut.runProper_refines
#print axioms NPAdjustment.JointHiddenCut.search_probes_le
