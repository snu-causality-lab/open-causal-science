import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AllHiddenCuts
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFullGraphCharacterization

/-! The terminal graph for a treatment set. A clique on the treated
terminals represents connectivity to any treatment, after moralization. -/

namespace NPAdjustment.JointTerminalCuts

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.HiddenTerminalCuts NPAdjustment.OrdinaryProjectionAdapter
open NPAdjustment.DagAdjustmentCompletion (dag_augmentation_iff_moral)
open NPAdjustment.JointFullGraphCharacterization
open NPAdjustment.ConditionII (augment avoiding)
open NPAdjustment.SetEndpointAugmentation (closure separated
  separated_iff_no_augmented_reach)
open NPAdjustment.JointOutcomeBoundary (roots root_outside_allowed)
open NPAdjustment.JointCanonicalAdjustment (completion completion_closure
  has_valid_extension_iff_completion ancestor_to_original validFor)

variable {V : Type}

def Allowed (e : Rel V) (A obs : V → Prop) (y v : V) : Prop :=
  obs v ∧ ¬ JointGraph.Forbidden e A y v

abbrev Term (obs A : V → Prop) (y : V) := {v : V // ¬ obs v ∨ A v ∨ v = y}

abbrev endpoint (obs A : V → Prop) (y : V) : Term obs A y := ⟨y, .inr (.inr rfl)⟩

abbrev source (obs A : V → Prop) (y : V) (a : V) (ha : A a) : Term obs A y :=
  ⟨a, .inr (.inl ha)⟩

abbrev backdoor (e : Rel V) (A : V → Prop) (y : V) := JointGraph.Backdoor e A y

def baselineAnc (h : Rel V) (A : V → Prop) (y : V) :=
  closure (dag h) A y (fun _ => False)

def baseline (h : Rel V) (A : V → Prop) (y : V) (allowed : V → Prop) :=
  Residual (MoralEdge h (baselineAnc h A y)) allowed

def perVertex (h : Rel V) (allowed : V → Prop) (q : V) :=
  Residual (MoralEdge h (fun v => Ancestor h v q)) allowed

def terminalProblem (e : Rel V) (A obs : V → Prop) (y a : V) (ha : A a) :
    TerminalProblem (Term obs A y) V where
  treatment := source obs A y a ha
  outcome := endpoint obs A y
  allowed := Allowed e A obs y
  baseline := fun s t =>
    Compress (baseline (backdoor e A y) A y (Allowed e A obs y)) Subtype.val s t ∨
      A s.val ∧ A t.val
  vertexEdges := fun q s t => perVertex (backdoor e A y) (Allowed e A obs y) q s.val t.val

variable {e : Rel V} {A obs : V → Prop} {y a : V}

theorem observed_valid_iff {Z : V → Prop} :
    observedValid e obs A y Z ↔ validFor (dag (backdoor e A y)) A y (Allowed e A obs y) Z := by
  constructor
  · intro h
    exact ⟨fun {_} hz => ⟨h.1 _ hz, h.2.1 hz⟩, h.2.2⟩
  · intro h
    exact ⟨fun _ hz => (h.1 hz).1, fun {_} hz => (h.1 hz).2, h.2⟩

theorem no_allowed_treatment {v : V} (hv : A v) : ¬ Allowed e A obs y v :=
  fun h => h.2 (.inl hv)

theorem no_allowed_outcome (causal : roots (dag e) A y y) : ¬ Allowed e A obs y y :=
  fun h => root_outside_allowed causal h.2

/-- Removing allowed vertices from the moral ancestors of a required
vertex leaves only hidden vertices and treatments. -/
theorem residual_terminal {q v : V} (hq : Allowed e A obs y q)
    (path : Ancestor (backdoor e A y) v q) (outside : ¬ Allowed e A obs y v) :
    ¬ obs v ∨ A v := by
  classical
  by_cases seen : obs v
  · refine .inr ?_
    have forbidden : JointGraph.Forbidden e A y v :=
      Classical.byContradiction (fun h => outside ⟨seen, h⟩)
    rcases forbidden with treated | ⟨w, root, downstream⟩
    · exact treated
    · exact (hq.2 (.inr ⟨w, root, ancestor_trans downstream
        (JointCanonicalAdjustment.ancestor_map (fun {_ _} h => h.1) path)⟩)).elim
  · exact .inl seen

private def ancestorParts (h : Rel V) (A : V → Prop) (y : V) (req : V → Prop) :
    Option (Subtype req) → V → Prop
  | none => baselineAnc h A y
  | some q => fun v => Ancestor h v q.val

private theorem closed_parts (h : Rel V) (A : V → Prop) (y : V) (req : V → Prop)
    (i : Option (Subtype req)) : ParentClosed h (ancestorParts h A y req i) := by
  intro s t edge member
  have step : Ancestor h s t := .tail (.refl s) edge
  cases i with
  | none =>
    obtain ⟨u, target, path⟩ := member
    exact ⟨u, target, ancestor_trans step path⟩
  | some q => exact ancestor_trans step member

private theorem closure_eq_union (h : Rel V) (A : V → Prop) (y : V) (req : V → Prop) :
    closure (dag h) A y req = fun v => ∃ i, ancestorParts h A y req i v := by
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
      · exact impossible.elim
    | some q => exact ⟨q.val, .inr (.inr q.property), member⟩

private theorem residual_deletes_completion (h : Rel V) (A : V → Prop) (y : V)
    (allowed req : V → Prop) :
    Residual (MoralEdge h (closure (dag h) A y req)) (completion (dag h) A y allowed req) =
    Residual (MoralEdge h (closure (dag h) A y req)) allowed := by
  funext s t
  apply propext
  constructor
  · rintro ⟨edge, hs, ht⟩
    exact ⟨edge, fun p => hs ⟨p, edge.2.1⟩, fun p => ht ⟨p, edge.2.2.1⟩⟩
  · rintro ⟨edge, hs, ht⟩
    exact ⟨edge, fun p => hs p.1, fun p => ht p.1⟩

private theorem terminal_graph (ha : A a) {req : V → Prop}
    (permitted : Subset req (Allowed e A obs y)) :
    let h := backdoor e A y
    let allowed := Allowed e A obs y
    let p := terminalProblem e A obs y a ha
    Residual (MoralEdge h (closure (dag h) A y req)) allowed =
      EdgeUnion (baseline h A y allowed) (Expand (T := Term obs A y) Subtype.val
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
      have es := residual_terminal (permitted q.property) edge.1.2.1 edge.2.1
      have et := residual_terminal (permitted q.property) edge.1.2.2.1 edge.2.2
      have embed : ∀ {v : V}, (¬ obs v ∨ A v) → ¬ obs v ∨ A v ∨ v = y :=
        fun h => h.elim Or.inl (fun e => .inr (.inl e))
      exact .inr ⟨⟨s, embed es⟩, ⟨t, embed et⟩, rfl, rfl, q.val, q.property, edge⟩
  · rintro (base | ⟨⟨s', _⟩, ⟨t', _⟩, hs, ht, q, reqQ, edge⟩)
    · exact ⟨none, base⟩
    · change s' = s at hs
      change t' = t at ht
      subst s'
      subst t'
      exact ⟨some ⟨q, reqQ⟩, edge⟩

private theorem clique_reach {T : Type} {edges : Edges T} {treated : T → Prop} {y a : T}
    (ha : treated a) :
    Reach (EdgeUnion edges (fun s t => treated s ∧ treated t)) y a ↔
      ∃ t, treated t ∧ Reach edges y t := by
  constructor
  · intro path
    have track {t : T} (r : Reach (EdgeUnion edges (fun s t => treated s ∧ treated t)) y t) :
        Reach edges y t ∨ ∃ b, treated b ∧ Reach edges y b := by
      induction r with
      | refl => exact .inl .refl
      | @step s t _ next ih =>
        rcases ih with prev | hit
        · rcases next with (old | fresh) | (old | fresh)
          · exact .inl (.step prev (.inl old))
          · exact .inr ⟨s, fresh.1, prev⟩
          · exact .inl (.step prev (.inr old))
          · exact .inr ⟨s, fresh.2, prev⟩
        · exact .inr hit
    rcases track path with reach | hit
    · exact ⟨a, ha, reach⟩
    · exact hit
  · rintro ⟨t, ht, reachable⟩
    exact .step (reachable.inclusion (fun {_ _} h => .inl h)) (.inl (.inr ⟨ht, ha⟩))

private theorem separated_iff_moral {h : Rel V} {Z : V → Prop}
    (irrefl : ∀ v, ¬ h v v) (different : ¬ A y) (notY : ¬ Z y)
    (notA : ∀ a, A a → ¬ Z a) :
    separated (dag h) A y Z ↔ ∀ a, A a →
      ¬ Reach (Residual (MoralEdge h (closure (dag h) A y Z)) Z) a y := by
  have eq : avoiding (augment (dag h) (closure (dag h) A y Z)) Z =
      Residual (MoralEdge h (closure (dag h) A y Z)) Z := by
    funext u v
    apply propext
    have iff := dag_augmentation_iff_moral h irrefl (closure (dag h) A y Z) u v
    change augment (dag h) (closure (dag h) A y Z) u v ↔ _ at iff
    rw [avoiding, Residual, iff]
    exact ⟨fun ⟨hu, hv, edge⟩ => ⟨edge, hu, hv⟩, fun ⟨edge, hu, hv⟩ => ⟨hu, hv, edge⟩⟩
  rw [separated_iff_no_augmented_reach _ _ _ _ different notY notA, eq]

/-- A permitted requirement has an observed valid extension exactly when
the combined terminal graph disconnects the outcome from the treatment clique. -/
theorem terminal_feasibility (ha : A a) (irrefl : ∀ v, ¬ e v v)
    (causal : roots (dag e) A y y) :
    (terminalProblem e A obs y a ha).TerminalFeasibility (observedValid e obs A y) := by
  intro req permitted
  let h := backdoor e A y
  let allowed := Allowed e A obs y
  let p := terminalProblem e A obs y a ha
  have different : ¬ A y := causal.1
  have notY : ¬ allowed y := no_allowed_outcome causal
  have notA (a : V) (ha : A a) : ¬ allowed a := no_allowed_treatment ha
  change (∃ z, observedValid e obs A y z ∧ Subset req z) ↔
    ¬ Reach (p.constraint req) p.outcome p.treatment
  simp only [observed_valid_iff]
  rw [has_valid_extension_iff_completion (dag h) A allowed req y different notY notA permitted]
  simp only [validFor, and_iff_right (show Subset (completion (dag h) A y allowed req) allowed from
    fun {_} h => h.1)]
  have permitted' : Subset req allowed := permitted
  have completion_eq := completion_closure (g := dag h) (sources := A) (target := y) permitted'
  rw [separated_iff_moral (fun v h => irrefl v h.1) different
    (fun hy => notY hy.1) (fun a ha hz => notA a ha hz.1),
    completion_eq, residual_deletes_completion, terminal_graph ha permitted]
  let compressed := EdgeUnion (Compress (baseline h A y allowed) (Subtype.val : Term obs A y → V))
    (fun s t => ∃ q, req q ∧ p.vertexEdges q s t)
  have clique : p.constraint req = EdgeUnion compressed (fun s t => A s.val ∧ A t.val) := by
    funext s t
    apply propext
    change ((Compress (baseline h A y allowed) Subtype.val s t ∨ A s.val ∧ A t.val) ∨ _) ↔
      (Compress (baseline h A y allowed) Subtype.val s t ∨ _) ∨ A s.val ∧ A t.val
    exact ⟨fun h => h.elim (fun h => h.elim (fun h => .inl (.inl h)) Or.inr)
      (fun h => .inl (.inr h)), fun h => h.elim
      (fun h => h.elim (fun h => .inl (.inl h)) Or.inr) (fun h => .inl (.inr h))⟩
  rw [clique, clique_reach (edges := compressed) (treated := fun t : Term obs A y => A t.val)
    (y := p.outcome) (a := p.treatment) (show A p.treatment.val from ha)]
  constructor
  · intro noConnect ⟨t, ht, connects⟩
    have expanded := (terminal_compression_iff (baseline h A y allowed) Subtype.val
      (fun s t => ∃ q, req q ∧ p.vertexEdges q s t) p.outcome t).mpr connects
    exact noConnect t.val ht expanded.reverse
  · intro noConnect t ht connects
    let tt := source obs A y t ht
    have contracted := (terminal_compression_iff (baseline h A y allowed) Subtype.val
      (fun s t => ∃ q, req q ∧ p.vertexEdges q s t) p.outcome tt).mp connects.reverse
    exact noConnect ⟨tt, ht, contracted⟩

theorem exists_valid_iff_baseline_disconnected (ha : A a) (irrefl : ∀ v, ¬ e v v)
    (causal : roots (dag e) A y y) :
    let p := terminalProblem e A obs y a ha
    (∃ z, observedValid e obs A y z) ↔ ¬ Reach p.baseline p.outcome p.treatment := by
  let p := terminalProblem e A obs y a ha
  have empty_constraint : p.constraint (fun _ => False) = p.baseline := by
    funext s t
    simp [TerminalProblem.constraint]
  have feas := terminal_feasibility (obs := obs) ha irrefl causal (fun _ => False) (fun {_} h => h.elim)
  rw [empty_constraint] at feas
  exact ⟨fun ⟨z, hz⟩ => feas.mp ⟨z, hz, fun {_} h => h.elim⟩,
    fun h => let ⟨z, hz, _⟩ := feas.mpr h; ⟨z, hz⟩⟩

theorem hiddenCut_treated (ha : A a) {side : Term obs A y → Bool}
    (cut : (terminalProblem e A obs y a ha).hiddenCut side) (v : V) (hv : A v) :
    side (source obs A y v hv) = false :=
  (cut.2.2 (.inr ⟨hv, ha⟩)).trans cut.1

end NPAdjustment.JointTerminalCuts

#print axioms NPAdjustment.JointTerminalCuts.terminal_feasibility
#print axioms NPAdjustment.JointTerminalCuts.exists_valid_iff_baseline_disconnected
