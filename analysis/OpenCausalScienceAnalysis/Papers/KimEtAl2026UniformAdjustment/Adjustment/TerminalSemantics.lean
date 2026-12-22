import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagAdjustmentCompletion
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.RestrictedBackdoorProjection

/-!
The hidden-terminal feasibility criterion for the proper-backdoor DAG:
canonical completion, residual moral union, and terminal compression.
-/
namespace NPAdjustment.TerminalSemantics

open CtfLean.BowDownward (Rel Ancestor)
open NPAdjustment.ConditionII (AncestorClosure)
open NPAdjustment.HiddenTerminalCuts
open NPAdjustment.DagAdjustmentCompletion
open NPAdjustment.RestrictedBackdoorProjection (Forbidden CausalNode Backdoor)

variable {V : Type}

def Allowed (e : Rel V) (a y : V) (obs : V → Prop) (v : V) : Prop :=
  obs v ∧ ¬ Forbidden e a y v

def Term (obs : V → Prop) (a y : V) := {v : V // ¬ obs v ∨ v = a ∨ v = y}

def baselineAnc (h : Rel V) (a y : V) := AncestorClosure (dagView h) a y (fun _ => False)

def baseline (h : Rel V) (a y : V) (allowed : V → Prop) :=
  Residual (MoralEdge h (baselineAnc h a y)) allowed

def perVertex (h : Rel V) (allowed : V → Prop) (q : V) :=
  Residual (MoralEdge h (fun v => Ancestor h v q)) allowed

def terminalProblem (e : Rel V) (a y : V) (obs : V → Prop) :
    TerminalProblem (Term obs a y) V where
  treatment := ⟨a, .inr (.inl rfl)⟩
  outcome := ⟨y, .inr (.inr rfl)⟩
  allowed := Allowed e a y obs
  baseline := Compress (baseline (Backdoor e a y) a y (Allowed e a y obs)) Subtype.val
  vertexEdges := fun q s t => perVertex (Backdoor e a y) (Allowed e a y obs) q s.val t.val

private theorem trans {h : Rel V} {u v w : V}
    (left : Ancestor h u v) (right : Ancestor h v w) : Ancestor h u w := by
  induction right with
  | refl => exact left
  | tail _ edge ih => exact .tail ih edge

private theorem original_ancestor {e : Rel V} {a y u v : V}
    (r : Ancestor (Backdoor e a y) u v) : Ancestor e u v := by
  induction r with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih edge.1

theorem residual_terminal {e : Rel V} {a y q v : V} {obs : V → Prop}
    (hq : Allowed e a y obs q) (r : Ancestor (Backdoor e a y) v q)
    (remains : ¬ Allowed e a y obs v) : ¬ obs v ∨ v = a := by
  classical
  by_cases observed : obs v
  · right
    have forbidden : Forbidden e a y v := Classical.byContradiction (fun hf => remains ⟨observed, hf⟩)
    rcases forbidden with eq | ⟨w, causal, downstream⟩
    · exact eq
    · exact False.elim (hq.2 (.inr ⟨w, causal, trans downstream (original_ancestor r)⟩))
  · exact .inl observed

private def ancestryParts (h : Rel V) (a y : V) (req : V → Prop) :
    Option (Subtype req) → V → Prop
  | none => baselineAnc h a y
  | some q => fun v => Ancestor h v q.val

private theorem closed_parts (h : Rel V) (a y : V) (req : V → Prop)
    (i : Option (Subtype req)) : ParentClosed h (ancestryParts h a y req i) := by
  intro s t edge member
  have step : Ancestor h s t := .tail (.refl s) edge
  cases i with
  | none =>
    obtain ⟨u, target, r⟩ := member
    exact ⟨u, target, trans step r⟩
  | some q => exact trans step member

private theorem closure_eq_union (h : Rel V) (a y : V) (req : V → Prop) :
    AncestorClosure (dagView h) a y req = (fun v => ∃ i, ancestryParts h a y req i v) := by
  funext v
  apply propext
  constructor
  · rintro ⟨t, ha | hy | hq, path⟩
    · exact ⟨none, t, .inl ha, path⟩
    · exact ⟨none, t, .inr (.inl hy), path⟩
    · exact ⟨some ⟨t, hq⟩, path⟩
  · rintro ⟨i, member⟩
    cases i with
    | none =>
      obtain ⟨t, ha | hy | impossible, path⟩ := member
      · exact ⟨t, .inl ha, path⟩
      · exact ⟨t, .inr (.inl hy), path⟩
      · exact False.elim impossible
    | some q => exact ⟨q.val, .inr (.inr q.property), member⟩

private theorem residual_deletes_completion (h : Rel V) (a y : V)
    (allowed req : V → Prop) :
    Residual (MoralEdge h (AncestorClosure (dagView h) a y req))
      (Completion h a y allowed req) =
    Residual (MoralEdge h (AncestorClosure (dagView h) a y req)) allowed := by
  funext s t
  apply propext
  constructor
  · rintro ⟨edge, hs, ht⟩
    exact ⟨edge, fun p => hs ⟨p, edge.2.1⟩, fun p => ht ⟨p, edge.2.2.1⟩⟩
  · rintro ⟨edge, hs, ht⟩
    exact ⟨edge, fun p => hs p.1, fun p => ht p.1⟩

private theorem terminal_graph (e : Rel V) (a y : V) (obs req : V → Prop)
    (permitted : Subset req (Allowed e a y obs)) :
    let h := Backdoor e a y
    let allowed := Allowed e a y obs
    let p := terminalProblem e a y obs
    Residual (MoralEdge h (AncestorClosure (dagView h) a y req)) allowed =
      EdgeUnion (baseline h a y allowed) (Expand (T := Term obs a y) Subtype.val
        (fun s t => ∃ q, req q ∧ p.vertexEdges q s t)) := by
  dsimp only
  rw [closure_eq_union, residual_moral_union _ _ (closed_parts _ _ _ _)]
  funext s t
  apply propext
  constructor
  · rintro ⟨i, edge⟩
    cases i with
    | none => exact .inl edge
    | some q =>
      have es : ¬ obs s ∨ s = a := residual_terminal (permitted q.property) edge.1.2.1 edge.2.1
      have et : ¬ obs t ∨ t = a := residual_terminal (permitted q.property) edge.1.2.2.1 edge.2.2
      have embed : ∀ {v : V}, (¬ obs v ∨ v = a) → ¬ obs v ∨ v = a ∨ v = y :=
        fun h => h.elim Or.inl (fun e => .inr (.inl e))
      exact .inr ⟨⟨s, embed es⟩, ⟨t, embed et⟩, rfl, rfl, q.val, q.property, edge⟩
  · rintro (base | ⟨⟨s', _⟩, ⟨t', _⟩, hs, ht, q, reqQ, edge⟩)
    · exact ⟨none, base⟩
    · change s' = s at hs
      change t' = t at ht
      subst s'
      subst t'
      exact ⟨some ⟨q, reqQ⟩, edge⟩

/-- The exact feasibility premise used by the terminal-cut search, derived
from the proper-backdoor graph and full-DAG forbidden set. -/
theorem terminal_feasibility (e : Rel V) (a y : V) (obs : V → Prop)
    (irrefl : ∀ v, ¬ e v v) (different : a ≠ y) (causal : Ancestor e a y) :
    (terminalProblem e a y obs).TerminalFeasibility
      (Valid (Backdoor e a y) a y (Allowed e a y obs)) := by
  intro req permitted
  let h := Backdoor e a y
  let allowed := Allowed e a y obs
  let p := terminalProblem e a y obs
  have notA : ¬ allowed a := fun ha => ha.2 (.inl rfl)
  have notY : ¬ allowed y := fun hy =>
    hy.2 (.inr ⟨y, ⟨Ne.symm different, causal, .refl _⟩, .refl _⟩)
  have simple : ∀ v, ¬ h v v := fun v hv => irrefl v hv.1
  change (∃ z, Valid h a y allowed z ∧ Subset req z) ↔
    ¬ Reach (p.constraint req) p.outcome p.treatment
  rw [has_valid_extension_iff_completion' h simple a y different allowed req notA notY permitted]
  simp only [Valid]
  rw [and_iff_right (show Subset (Completion h a y allowed req) allowed from fun {_} m => m.1)]
  rw [separated_iff_moral_disconnected h simple a y _ different
    (fun h => notA h.1) (fun h => notY h.1)]
  rw [completion_ancestry (parent := h) (a := a) (y := y) (allowed := allowed) permitted,
    residual_deletes_completion h a y allowed req, terminal_graph e a y obs req permitted]
  refine not_congr ?_
  have compressed := terminal_compression_iff (baseline h a y allowed) Subtype.val
    (fun s t => ∃ q, req q ∧ p.vertexEdges q s t) p.treatment p.outcome
  exact compressed.trans ⟨Reach.reverse, Reach.reverse⟩

theorem added_edges_avoid_outcome {e : Rel V} {a y : V} {obs : V → Prop}
    (obsY : obs y) (different : a ≠ y)
    {q : V} (allowed : (terminalProblem e a y obs).allowed q)
    {s t : Term obs a y} (edge : (terminalProblem e a y obs).vertexEdges q s t) :
    s ≠ (terminalProblem e a y obs).outcome ∧ t ≠ (terminalProblem e a y obs).outcome := by
  have hs := residual_terminal allowed edge.1.2.1 edge.2.1
  have ht := residual_terminal allowed edge.1.2.2.1 edge.2.2
  constructor
  · intro same
    have val : s.val = y := congrArg Subtype.val same
    rcases hs with hidden | isA
    · exact hidden (val.symm ▸ obsY)
    · exact different (isA.symm.trans val)
  · intro same
    have val : t.val = y := congrArg Subtype.val same
    rcases ht with hidden | isA
    · exact hidden (val.symm ▸ obsY)
    · exact different (isA.symm.trans val)

/-- Every cut's available set is itself valid, as well as containing any
valid set that induces that cut. -/
theorem available_valid_in_dag (e : Rel V) (a y : V) (obs : V → Prop)
    (irrefl : ∀ v, ¬ e v v) (different : a ≠ y) (causal : Ancestor e a y)
    {cut : Term obs a y → Bool} (isCut : (terminalProblem e a y obs).hiddenCut cut) :
    Valid (Backdoor e a y) a y (Allowed e a y obs)
      ((terminalProblem e a y obs).available cut) := by
  let h := Backdoor e a y
  let p := terminalProblem e a y obs
  let allowed := Allowed e a y obs
  have notA : ¬ allowed a := fun ha => ha.2 (.inl rfl)
  have notY : ¬ allowed y := fun hy =>
    hy.2 (.inr ⟨y, ⟨Ne.symm different, causal, .refl _⟩, .refl _⟩)
  have simple : ∀ v, ¬ h v v := fun v hv => irrefl v hv.1
  refine p.available_valid (baselineAnc := baselineAnc h a y) (anc := Ancestor h)
    (terminal_feasibility e a y obs irrefl different causal) ?_ isCut Ancestor.refl ?_ ?_
  · intro req contains
    obtain ⟨z, valid, sub⟩ := contains
    have reqAllowed : Subset req allowed := fun {_} own => valid.1 (sub own)
    have completionValid := (has_valid_extension_iff_completion' h simple a y different
      allowed req notA notY reqAllowed).mp ⟨z, valid, sub⟩
    have same : p.complete (baselineAnc h a y) (Ancestor h) req =
        Completion h a y allowed req := by
      funext v
      apply propext
      constructor
      · rintro ⟨permit, base | ⟨u, own, path⟩⟩
        · obtain ⟨u, target, path⟩ := base
          exact ⟨permit, u, target.elim Or.inl (fun h' => .inr (h'.elim Or.inl False.elim)), path⟩
        · exact ⟨permit, u, .inr (.inr own), path⟩
      · rintro ⟨permit, u, ha | hy | own, path⟩
        · exact ⟨permit, .inl ⟨u, .inl ha, path⟩⟩
        · exact ⟨permit, .inl ⟨u, .inr (.inl hy), path⟩⟩
        · exact ⟨permit, .inr ⟨u, own, path⟩⟩
    rw [same]
    exact completionValid
  · intro q s t _ inBase edge
    have included : Subset (fun v => Ancestor h v q) (baselineAnc h a y) := by
      intro v path
      obtain ⟨u, target, onward⟩ := inBase
      exact ⟨u, target, trans path onward⟩
    exact .step .refl (.inl ⟨moral_mono included edge.1, edge.2⟩)
  · intro q q' s t _ _ ancestor edge
    exact ⟨moral_mono (fun {_} path => trans path ancestor) edge.1, edge.2⟩

theorem reduced_condition_i_search (e : Rel V) (a y : V) (obs : V → Prop)
    (irrefl : ∀ v, ¬ e v v) (different : a ≠ y) (causal : Ancestor e a y)
    (adjacent : Edges V) (spouses colliders roots : Vertices V) :
    let p := terminalProblem e a y obs
    TerminalProblem.ConditionIFails (Valid (Backdoor e a y) a y (Allowed e a y obs)) adjacent spouses colliders roots ↔
      ∃ side, p.reducedCut (p.relevant spouses colliders) side ∧
        p.findsPath side adjacent spouses colliders roots := by
  exact (terminalProblem e a y obs).conditionI_failure_iff_reduced_search
    (terminal_feasibility e a y obs irrefl different causal) (fun _ valid => valid.1)

end NPAdjustment.TerminalSemantics

#print axioms NPAdjustment.TerminalSemantics.residual_terminal
#print axioms NPAdjustment.TerminalSemantics.terminal_feasibility
#print axioms NPAdjustment.TerminalSemantics.added_edges_avoid_outcome
#print axioms NPAdjustment.TerminalSemantics.available_valid_in_dag
#print axioms NPAdjustment.TerminalSemantics.reduced_condition_i_search
