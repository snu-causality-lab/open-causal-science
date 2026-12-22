import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointTerminalCuts
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProperOutcomeCharacterization

namespace NPAdjustment.JointHiddenCut

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.HiddenTerminalCuts NPAdjustment.JointTerminalCuts
open NPAdjustment.OrdinaryProjectionAdapter (dag projection)
open NPAdjustment.JointFullGraphCharacterization
open NPAdjustment.JointOutcomeBoundary (properBackdoor roots)
open NPAdjustment.JointBoundaryPaths (rungeColliders)
open NPAdjustment.JointConditionI (excluded passes passesII)
open NPAdjustment.JointConditionIObserved
open NPAdjustment.JointCommonModel (JointAction)

variable {V : Type} {e : Rel V} {A obs : V → Prop} {y a : V}

def candidates (p : TerminalProblem (Term obs A y) V) (g : Diagram V)
    (side : Term obs A y → Bool) : V → Prop :=
  p.cutCandidates (excluded g A y) (rungeColliders g A y) side

def ViolationAt (p : TerminalProblem (Term obs A y) V) (g : Diagram V)
    (side : Term obs A y → Bool) : Prop :=
  p.hiddenCut side ∧
    ∃ n w inside, excluded g A y n ∧ roots g A y w ∧ candidates p g side n ∧
      ColliderPath (properBackdoor g A y) (fun v => rungeColliders g A y v ∧ candidates p g side v)
        n true w true inside

def FindsViolation (e : Rel V) (obs A : V → Prop) (y a : V) (ha : A a) : Prop :=
  ∃ side, ViolationAt (terminalProblem e A obs y a ha) (projection e obs) side

private theorem path_map {g : Diagram V} {K L : V → Prop}
    {x y : V} {i o : Bool} {inside : List V} (path : ColliderPath g K x i y o inside)
    (map : ∀ v ∈ inside, K v → L v) : ColliderPath g L x i y o inside := by
  induction path with
  | single ne edge => exact .single ne edge
  | prepend ne₁ ne₂ fresh edge admissible _ ih =>
    exact .prepend ne₁ ne₂ fresh edge (map _ List.mem_cons_self admissible)
      (ih (fun v mem => map v (List.mem_cons_of_mem _ mem)))

private theorem path_inside {g : Diagram V} {K : V → Prop}
    {x y : V} {i o : Bool} {inside : List V} (path : ColliderPath g K x i y o inside) :
    ∀ v ∈ inside, K v := by
  induction path with
  | single _ _ => simp
  | prepend _ _ _ _ here _ ih =>
    intro v mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact here
    · exact ih v h

/-- The joint cut loop detects exactly the failures of Condition I. -/
theorem finds_violation_iff (s : Setup e obs A y) (ha : A a) :
    FindsViolation e obs A y a ha ↔ ¬ passes (projection e obs) A y := by
  let p := terminalProblem e A obs y a ha
  let g := projection e obs
  have semantics := terminal_feasibility (obs := obs) ha
    (fun v edge => Nat.lt_irrefl (s.rank v) (s.ranked edge)) s.targetRoot
  rw [passes_iff_no_observed_failure]
  constructor
  · rintro ⟨side, cut, n, w, inside, exc, root, nCan, path⟩ notNot
    apply notNot
    let required : V → Prop := fun v => v ∈ n :: inside
    have available : Subset required (p.available side) := by
      intro v member
      have can : candidates p g side v := by
        rcases List.mem_cons.mp member with rfl | mem
        · exact nCan
        · exact (path_inside path v mem).2
      exact ((p.cutCandidates_iff_available _ _ _ _).mp can).1
    obtain ⟨Z, fullValid, contains⟩ := (p.valid_containing_iff_hidden_cut semantics
      (fun {_} member => (available member).1)).mpr ⟨side, cut, available⟩
    exact ⟨n, w, inside, Z, fullValid.1, exc, root, path_map path (fun _ _ h => h.1),
      (s.observed_valid_iff_projected fullValid.1).mp fullValid, contains List.mem_cons_self,
      fun v hv => contains (List.mem_cons_of_mem n hv)⟩
  · intro notNot
    have failure : observedFailure e obs A y := Classical.byContradiction notNot
    obtain ⟨n, w, inside, Z, seenZ, exc, root, path, projectedValid, zn, rest⟩ := failure
    have fullValid := (s.observed_valid_iff_projected seenZ).mpr projectedValid
    let req : V → Prop := fun v => v ∈ n :: inside
    have contained : Subset req Z := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact zn
      · exact rest v h
    have allowed : Subset req p.allowed :=
      fun {_} hv => observed_valid_iff.mp fullValid |>.1 (contained hv)
    obtain ⟨side, cut, availability⟩ :=
      (p.valid_containing_iff_hidden_cut semantics allowed).mp ⟨Z, fullValid, contained⟩
    refine ⟨side, cut, n, w, inside, exc, root, ?_, ?_⟩
    · exact (p.cutCandidates_iff_available _ _ _ _).mpr ⟨availability List.mem_cons_self, .inl exc⟩
    · exact path_map path (fun v mem hc => ⟨hc, (p.cutCandidates_iff_available _ _ _ _).mpr
        ⟨availability (List.mem_cons_of_mem n mem), .inr hc⟩⟩)

def Accepts (e : Rel V) (obs A : V → Prop) (y a : V) (ha : A a) : Prop :=
  let p := terminalProblem e A obs y a ha
  ¬ Reach p.baseline p.outcome p.treatment ∧ passesII (projection e obs) A y ∧
    ¬ FindsViolation e obs A y a ha

noncomputable def result (e : Rel V) (obs A : V → Prop) (y a : V) (ha : A a) : Option (V → Prop) := by
  classical
  exact if Accepts e obs A y a ha then some (Setup.rungeSet e obs A y) else none

/-- The algorithm may reject before a valid baseline is available. A
disconnected baseline supplies a setup used only in the correctness proof. -/
theorem accepts_iff (ha : A a) (rank : V → ℕ) (ranked : ∀ {u v}, e u v → rank u < rank v)
    (seenA : ∀ a, A a → obs a) (seenY : obs y) (causal : roots (dag e) A y y) :
    Accepts e obs A y a ha ↔
      (∃ Z, observedValid e obs A y Z) ∧ passes (projection e obs) A y ∧ passesII (projection e obs) A y := by
  have feasibility := exists_valid_iff_baseline_disconnected (obs := obs) ha
    (fun v edge => Nat.lt_irrefl _ (ranked edge)) causal
  constructor
  · rintro ⟨disconnected, second, noFound⟩
    obtain ⟨Z, valid⟩ := feasibility.mpr disconnected
    let s : Setup e obs A y := ⟨rank, ranked, seenA, seenY, causal, Z, valid⟩
    exact ⟨⟨Z, valid⟩, Classical.byContradiction (fun fail => noFound ((finds_violation_iff s ha).mpr fail)),
      second⟩
  · rintro ⟨⟨Z, valid⟩, first, second⟩
    let s : Setup e obs A y := ⟨rank, ranked, seenA, seenY, causal, Z, valid⟩
    exact ⟨feasibility.mp ⟨Z, valid⟩, second, fun found => (finds_violation_iff s ha).mp found first⟩

theorem result_some_iff (ha : A a) (Z : V → Prop) :
    result e obs A y a ha = some Z ↔
      Accepts e obs A y a ha ∧ Z = Setup.rungeSet e obs A y := by
  classical
  by_cases accepted : Accepts e obs A y a ha <;> simp [result, accepted, eq_comm]

theorem result_none_iff (ha : A a) :
    result e obs A y a ha = none ↔ ¬ Accepts e obs A y a ha := by
  classical
  by_cases accepted : Accepts e obs A y a ha <;> simp [result, accepted]

private theorem last_treatment_on_path (ha : A a) {v : V} (walk : Ancestor e a v) :
    A v ∨ (¬ A v ∧ ∃ last first, A last ∧ e last first ∧ ¬ A first ∧
      JointGraph.UntreatedPath e A first v) := by
  classical
  induction walk with
  | refl => exact .inl ha
  | @tail u v prior link ih =>
    by_cases av : A v
    · exact .inl av
    rcases ih with atU | ⟨notU, last, first, hlast, hlink, hfirst, stem⟩
    · exact .inr ⟨av, u, v, atU, link, av, .refl _⟩
    · exact .inr ⟨av, last, first, hlast, hlink, hfirst, .tail stem ⟨link, notU, av⟩⟩

theorem proper_path_iff_ancestor (notY : ¬ A y) :
    roots (dag e) A y y ↔ ∃ a, A a ∧ Ancestor e a y := by
  change JointGraph.CausalNode e A y y ↔ _
  constructor
  · rintro ⟨_, a, b, ha, first, _, stem, _⟩
    have path : Ancestor e b y := JointCanonicalAdjustment.ancestor_map (fun {_ _} e => e.1) stem
    exact ⟨a, ha, ancestor_trans (.tail (.refl a) first) path⟩
  · rintro ⟨a, ha, p⟩
    rcases last_treatment_on_path ha p with bad | ⟨_, last, b, hlast, first, hb, stem⟩
    · exact (notY bad).elim
    · exact ⟨notY, last, b, hlast, first, hb, stem, .refl _⟩

end NPAdjustment.JointHiddenCut

#print axioms NPAdjustment.JointHiddenCut.finds_violation_iff
#print axioms NPAdjustment.JointHiddenCut.accepts_iff
