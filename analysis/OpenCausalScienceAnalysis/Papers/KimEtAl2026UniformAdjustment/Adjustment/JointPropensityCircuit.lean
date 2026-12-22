import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityTrail
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagRowFactorization

/-! Route independent exogenous bits on a DAG and report the XOR of two
bits at a collider. Conditioned nodes retain reports, but raw bit carriers
are masked there. The model uses only local finite site noise. -/

namespace NPAdjustment.JointPropensity.Circuit

open CtfLean.BowDownward CtfLean.WorldTerms NPAdjustment.FullDagRouting
open NPAdjustment.JointPropensity.Trail (unconditionedSources)

variable {V Raw Report : Type} {g : Graph V} {condition : V → Prop}

abbrev Route (g : Graph V) (condition : V → Prop) :=
  Ancestor (unconditionedSources g.parent condition)

structure Layout (g : Graph V) (condition : V → Prop) (Raw Report : Type) where
  source : Raw → V
  gate : Report → V
  left : Report → Raw
  right : Report → Raw
  leftArrives : ∀ r, Route g condition (source (left r)) (gate r)
  rightArrives : ∀ r, Route g condition (source (right r)) (gate r)

abbrev block (Raw Report : Type) := (Raw → Bool) × (Report → Bool)

private theorem route_parent {s v : V} (path : Route g condition s v) (different : s ≠ v) :
    ∃ p, g.parent p v ∧ Route g condition s p ∧ ¬ condition p := by
  cases path with
  | refl => exact (different rfl).elim
  | tail earlier arrow => exact ⟨_, arrow.1, earlier, arrow.2⟩

noncomputable def rawInput (L : Layout g condition Raw Report) (r : Raw) (v : V)
    (noise : Raw → Bool) (parents : (p : V) → g.parent p v → block Raw Report) : Bool := by
  classical
  exact if same : L.source r = v then noise r
    else if path : Route g condition (L.source r) v then
      let route := route_parent path same
      (parents (Classical.choose route) (Classical.choose_spec route).1).1 r
    else false

noncomputable def reportInput (L : Layout g condition Raw Report) (r : Report) (v : V)
    (noise : Raw → Bool) (parents : (p : V) → g.parent p v → block Raw Report) : Bool := by
  classical
  exact if same : L.gate r = v then
      Bool.xor (rawInput L (L.left r) v noise parents) (rawInput L (L.right r) v noise parents)
    else if path : Route g condition (L.gate r) v then
      let route := route_parent path same
      (parents (Classical.choose route) (Classical.choose_spec route).1).2 r
    else false

/-- Each node stores its arriving reports, but materializes the raw slot
only when it is not a conditioning vertex. At the latter nodes, raw inputs
can be consumed by the XOR gate without being observable as coordinates. -/
noncomputable def step (L : Layout g condition Raw Report) :
    LocalStep g (fun _ => block Raw Report) (fun _ => Raw → Bool) := by
  classical
  exact fun v noise parents =>
    (fun r => if condition v then false else rawInput L r v noise parents,
     fun r => reportInput L r v noise parents)

noncomputable def factual (L : Layout g condition Raw Report) (noise : V → Raw → Bool) (v : V) :
    block Raw Report := runHard (localStepModel (step L)) noise (fun _ => none) v

def rootValue (L : Layout g condition Raw Report) (noise : V → Raw → Bool) (r : Raw) : Bool :=
  noise (L.source r) r

def reportValue (L : Layout g condition Raw Report) (noise : V → Raw → Bool) (r : Report) : Bool :=
  Bool.xor (rootValue L noise (L.left r)) (rootValue L noise (L.right r))

private theorem rawInput_exact (L : Layout g condition Raw Report) (noise : V → Raw → Bool)
    (v : V) (r : Raw) (path : Route g condition (L.source r) v)
    (parents : (p : V) → g.parent p v → block Raw Report)
    (read : ∀ p h, Route g condition (L.source r) p → ¬ condition p →
      (parents p h).1 r = rootValue L noise r) :
    rawInput L r v (noise v) parents = rootValue L noise r := by
  classical
  unfold rawInput
  by_cases same : L.source r = v
  · rw [dite_eq_left same]
    simp only [rootValue, same]
  · rw [dite_eq_right same, dite_eq_left path]
    let route := route_parent path same
    exact read _ (Classical.choose_spec route).1
      (Classical.choose_spec route).2.1 (Classical.choose_spec route).2.2

private theorem reportInput_exact (L : Layout g condition Raw Report) (noise : V → Raw → Bool)
    (v : V) (r : Report) (path : Route g condition (L.gate r) v)
    (parents : (p : V) → g.parent p v → block Raw Report)
    (raw : ∀ p h r, Route g condition (L.source r) p → ¬ condition p →
      (parents p h).1 r = rootValue L noise r)
    (read : ∀ p h, Route g condition (L.gate r) p →
      (parents p h).2 r = reportValue L noise r) :
    reportInput L r v (noise v) parents = reportValue L noise r := by
  classical
  unfold reportInput
  by_cases same : L.gate r = v
  · rw [dite_eq_left same, rawInput_exact L noise v (L.left r) (same ▸ L.leftArrives r)
      parents (fun p h => raw p h (L.left r)),
      rawInput_exact L noise v (L.right r) (same ▸ L.rightArrives r)
        parents (fun p h => raw p h (L.right r))]
    rfl
  · rw [dite_eq_right same, dite_eq_left path]
    let route := route_parent path same
    exact read _ (Classical.choose_spec route).1 (Classical.choose_spec route).2.1

/-- At an unconditioned carrier the requested trek bit is exactly its
source noise. At an activation endpoint the stored report is exactly the
parity of its two routed source bits. -/
theorem factual_correct (L : Layout g condition Raw Report) (noise : V → Raw → Bool) (v : V) :
    (∀ r, Route g condition (L.source r) v → ¬ condition v →
      (factual L noise v).1 r = rootValue L noise r) ∧
    (∀ r, Route g condition (L.gate r) v →
      (factual L noise v).2 r = reportValue L noise r) := by
  classical
  induction v using (InvImage.wf g.rank Nat.lt_wfRel.wf).induction with
  | h v ih =>
    have raw (p : V) (h : g.parent p v) (r : Raw) (path : Route g condition (L.source r) p)
        (outside : ¬ condition p) : (factual L noise p).1 r = rootValue L noise r :=
      (ih p (g.parentBefore h)).1 r path outside
    have report (p : V) (h : g.parent p v) (r : Report) (path : Route g condition (L.gate r) p) :
        (factual L noise p).2 r = reportValue L noise r := (ih p (g.parentBefore h)).2 r path
    have equation : factual L noise v = step L v (noise v) (fun p _ => factual L noise p) := by
      unfold factual
      rw [runHard.eq_def]
      rfl
    constructor
    · intro r path outside
      rw [equation]
      change (if condition v then false else rawInput L r v (noise v) (fun p _ => factual L noise p)) = _
      rw [ite_eq_right outside]
      exact rawInput_exact L noise v r path _ (fun p h => raw p h r)
    · intro r path
      rw [equation]
      exact reportInput_exact L noise v r path _ raw (fun p h => report p h r)

/-- No conditioned node discloses its raw carriers. -/
theorem conditioned_raw_masked (L : Layout g condition Raw Report) (noise : V → Raw → Bool)
    (v : V) (selected : condition v) (r : Raw) : (factual L noise v).1 r = false := by
  classical
  unfold factual
  rw [runHard.eq_def]
  change (if condition v then false else _) = _
  exact ite_eq_left selected

/-- Reports that have no route to a vertex contribute a constant slot. This
and the raw mask ensure that the entire conditioned record is a function
only of the collider reports. -/
theorem unavailable_report_masked (L : Layout g condition Raw Report) (noise : V → Raw → Bool)
    (v : V) (r : Report) (unavailable : ¬ Route g condition (L.gate r) v) :
    (factual L noise v).2 r = false := by
  classical
  have different : L.gate r ≠ v := fun same => unavailable (same ▸ Ancestor.refl (L.gate r))
  unfold factual
  rw [runHard.eq_def]
  change reportInput L r v (noise v) (fun p _ => factual L noise p) = _
  unfold reportInput
  rw [dite_eq_right different, dite_eq_right unavailable]

end NPAdjustment.JointPropensity.Circuit

#print axioms NPAdjustment.JointPropensity.Circuit.factual_correct
#print axioms NPAdjustment.JointPropensity.Circuit.conditioned_raw_masked
#print axioms NPAdjustment.JointPropensity.Circuit.unavailable_report_masked
