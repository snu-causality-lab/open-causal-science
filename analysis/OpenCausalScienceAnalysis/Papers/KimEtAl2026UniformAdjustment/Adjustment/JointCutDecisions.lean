import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCutPaths
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointHiddenCutSpecification

/-! Executable reflection for the predicates used in the joint search.
Every unbounded path predicate is decided by bounded finite closure. -/

namespace NPAdjustment.JointCutDecisions

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.JointCutReachability NPAdjustment.JointCutPaths
open NPAdjustment.HiddenTerminalCuts
open NPAdjustment.OrdinaryProjectionAdapter (dag projection)
open NPAdjustment.RestrictedBackdoorProjection (HiddenTail ProjDirected ProjBidirected)
open NPAdjustment.SetEndpointAugmentation (closure separated)
open NPAdjustment.JointOutcomeBoundary (roots allowed valid boundary
  ancestralAllowed colliderUniverse runge ssr properBackdoor)
open NPAdjustment.JointConditionI (excluded passesII)
open NPAdjustment.JointBoundaryPaths (rungeColliders)
open NPAdjustment.ConditionII (augment Difference)
open NPAdjustment.JointTerminalCuts (Allowed Term baselineAnc baseline perVertex terminalProblem)
open NPAdjustment.JointHiddenCut (candidates ViolationAt)

variable {V : Type} [Fintype V] [DecidableEq V]

scoped instance (e : Rel V) [DecidableRel e] : DecidableRel (Ancestor e) :=
  decidableAncestor e

scoped instance (e : Rel V) [DecidableRel e] : DecidableRel (Reach e) :=
  decidableReach e

omit [Fintype V] [DecidableEq V] in
private theorem hidden_tail_iff {e : Rel V} {obs : V → Prop} {a b : V} :
    HiddenTail e obs a b ↔ Ancestor (fun u v => ¬ obs u ∧ e u v) a b := by
  constructor
  · intro path
    induction path with
    | here => exact .refl _
    | prepend hidden edge _ ih => exact ancestor_trans (.tail (.refl _) ⟨hidden, edge⟩) ih
  · intro path
    have join {x y z : V} (left : HiddenTail e obs x y) (right : HiddenTail e obs y z) :
        HiddenTail e obs x z := by
      induction left with
      | here => exact right
      | prepend hidden edge _ ih => exact .prepend hidden edge (ih right)
    induction path with
    | refl => exact .here _
    | tail _ e ih => exact join ih (.prepend e.1 e.2 (.here _))

scoped instance (e : Rel V) (obs : V → Prop) [DecidableRel e] [DecidablePred obs] :
    DecidableRel (HiddenTail e obs) := fun a b => decidable_of_iff
      (Ancestor (fun u v => ¬ obs u ∧ e u v) a b) hidden_tail_iff.symm

scoped instance (e : Rel V) (obs : V → Prop) [DecidableRel e] [DecidablePred obs] :
    DecidableRel (projection e obs).directed := fun a b => by
  change Decidable (ProjDirected e obs a b)
  unfold ProjDirected
  infer_instance

scoped instance (e : Rel V) (obs : V → Prop) [DecidableRel e] [DecidablePred obs] :
    DecidableRel (projection e obs).bidirected := fun a b => by
  change Decidable (ProjBidirected e obs a b)
  unfold ProjBidirected
  infer_instance

scoped instance (e : Rel V) [DecidableRel e] : DecidableRel (dag e).directed :=
  inferInstanceAs (DecidableRel e)

scoped instance (e : Rel V) : DecidableRel (dag e).bidirected :=
  fun _ _ => isFalse id

scoped instance (e : Rel V) (A : V → Prop) [DecidableRel e] [DecidablePred A] :
    DecidableRel (JointGraph.UntreatedPath e A) :=
  inferInstanceAs (DecidableRel (Ancestor (fun x y => e x y ∧ ¬ A x ∧ ¬ A y)))

scoped instance (e : Rel V) (A : V → Prop) [DecidableRel e] [DecidablePred A] (y : V) :
    DecidablePred (JointGraph.CausalNode e A y) := fun v => by
  unfold JointGraph.CausalNode
  infer_instance

scoped instance (e : Rel V) (A : V → Prop) [DecidableRel e] [DecidablePred A] (y : V) :
    DecidablePred (JointGraph.Forbidden e A y) := fun v => by
  unfold JointGraph.Forbidden
  infer_instance

scoped instance (e : Rel V) (A : V → Prop) [DecidableRel e] [DecidablePred A] (y : V) :
    DecidableRel (JointGraph.Backdoor e A y) := fun v u => by
  unfold JointGraph.Backdoor
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidablePred A] : DecidableRel (properBackdoor g A y).directed :=
  inferInstanceAs (DecidableRel (JointGraph.Backdoor g.directed A y))

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.bidirected] :
    DecidableRel (properBackdoor g A y).bidirected :=
  inferInstanceAs (DecidableRel g.bidirected)

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed] [DecidablePred A] :
    DecidablePred (roots g A y) :=
  inferInstanceAs (DecidablePred (JointGraph.CausalNode g.directed A y))

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed] [DecidablePred A] :
    DecidablePred (allowed g A y) := fun v => by
  unfold allowed
  infer_instance

scoped instance (g : Diagram V) (A Z : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidablePred A] [DecidablePred Z] : DecidablePred (closure g A y Z) := fun v => by
  unfold SetEndpointAugmentation.closure
  infer_instance

scoped instance (g : Diagram V) (Z : V → Prop) [DecidableRel g.directed] [DecidableRel g.bidirected]
    [DecidablePred Z] : DecidableRel (MSeparated g Z) := decidableSeparated g Z

scoped instance (g : Diagram V) (A Z : V → Prop) [DecidableRel g.directed] [DecidableRel g.bidirected]
    [DecidablePred A] [DecidablePred Z] : DecidablePred (fun v => separated g A v Z) := fun v => by
  unfold separated
  infer_instance

scoped instance (g : Diagram V) (K : V → Prop) [DecidableRel g.directed] [DecidableRel g.bidirected]
    [DecidablePred K] : DecidableRel (augment g K) := decidableAugment g K

scoped instance (g : Diagram V) (K R : V → Prop) [DecidableRel g.directed] [DecidableRel g.bidirected]
    [DecidablePred K] [DecidablePred R] : DecidablePred (boundary g K R) := fun v => by
  unfold boundary
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidablePred A] : DecidablePred (ancestralAllowed g A y) := fun v => by
  unfold ancestralAllowed JointCanonicalAdjustment.completion
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidableRel g.bidirected] [DecidablePred A] : DecidablePred (colliderUniverse g A y) := fun v => by
  unfold colliderUniverse
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidableRel g.bidirected] [DecidablePred A] : DecidablePred (runge g A y) := fun v => by
  unfold runge
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidableRel g.bidirected] [DecidablePred A] : DecidablePred (ssr g A y) := fun v => by
  unfold ssr
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidableRel g.bidirected] [DecidablePred A] : DecidablePred (rungeColliders g A y) := fun v => by
  unfold rungeColliders ConditionII.AncestralCollider
  letI := decidableHeadsPath (properBackdoor g A y) (colliderUniverse g A y)
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidableRel g.bidirected] [DecidablePred A] : DecidablePred (excluded g A y) := fun v => by
  unfold excluded
  infer_instance

scoped instance (g : Diagram V) (A : V → Prop) (y : V) [DecidableRel g.directed]
    [DecidableRel g.bidirected] [DecidablePred A] : Decidable (passesII g A y) := by
  unfold passesII JointGraphMoves.apart Difference
  infer_instance

scoped instance (e : Rel V) (A obs : V → Prop) (y : V) [DecidableRel e]
    [DecidablePred A] [DecidablePred obs] : DecidablePred (Allowed e A obs y) := fun v => by
  unfold Allowed
  infer_instance

scoped instance (e : Rel V) (S : V → Prop) [DecidableRel e] [DecidablePred S] :
    DecidableRel (MoralEdge e S) := fun x y => by
  unfold MoralEdge
  infer_instance

scoped instance (e : Rel V) (S : V → Prop) [DecidableRel e] [DecidablePred S] :
    DecidableRel (Residual e S) := fun x y => by
  unfold Residual
  infer_instance

scoped instance (e : Rel V) (A allowed : V → Prop) (y : V) [DecidableRel e]
    [DecidablePred A] [DecidablePred allowed] : DecidableRel (baseline e A y allowed) := by
  unfold baseline baselineAnc
  infer_instance

scoped instance (e : Rel V) (allowed : V → Prop) (x : V) [DecidableRel e]
    [DecidablePred allowed] : DecidableRel (perVertex e allowed x) := by
  unfold perVertex
  infer_instance

scoped instance (e : Rel V) (A obs : V → Prop) (y a : V) (ha : A a) [DecidableRel e]
    [DecidablePred A] [DecidablePred obs] :
    DecidablePred (terminalProblem e A obs y a ha).allowed :=
  inferInstanceAs (DecidablePred (Allowed e A obs y))

scoped instance (e : Rel V) (A obs : V → Prop) (y a : V) (ha : A a) [DecidableRel e]
    [DecidablePred A] [DecidablePred obs] :
    DecidableRel (terminalProblem e A obs y a ha).baseline := fun s t => by
  change Decidable (Reach (baseline (JointGraph.Backdoor e A y) A y (Allowed e A obs y)) s.val t.val ∨
    A s.val ∧ A t.val)
  infer_instance

scoped instance (e : Rel V) (A obs : V → Prop) (y a : V) (ha : A a) [DecidableRel e]
    [DecidablePred A] [DecidablePred obs] (q : V) :
    DecidableRel ((terminalProblem e A obs y a ha).vertexEdges q) := fun s t =>
  inferInstanceAs (Decidable (perVertex (JointGraph.Backdoor e A y) (Allowed e A obs y) q s.val t.val))

section Loop

variable {T : Type} [Fintype T]

scoped instance (edges : Edges T) [DecidableRel edges] (side : T → Bool) :
    Decidable (ConstantOn edges side) := by unfold ConstantOn; infer_instance

scoped instance (p : TerminalProblem T V) [DecidableRel p.baseline] (side : T → Bool) :
    Decidable (p.hiddenCut side) := by unfold TerminalProblem.hiddenCut; infer_instance

scoped instance (p : TerminalProblem T V) [DecidablePred p.allowed] [∀ q, DecidableRel (p.vertexEdges q)]
    (N C : V → Prop) [DecidablePred N] [DecidablePred C] (side : T → Bool) :
    DecidablePred (p.cutCandidates N C side) := fun q => by
  unfold TerminalProblem.cutCandidates TerminalProblem.relevant
  infer_instance

end Loop

scoped instance (obs A : V → Prop) (y : V) [DecidablePred obs] [DecidablePred A]
    (p : TerminalProblem (Term obs A y) V) [DecidableRel p.baseline] [DecidablePred p.allowed]
    [∀ q, DecidableRel (p.vertexEdges q)]
    (g : Diagram V) [DecidableRel g.directed] [DecidableRel g.bidirected] (side : Term obs A y → Bool) :
    Decidable (ViolationAt p g side) := by
  let K := fun v => rungeColliders g A y v ∧ candidates p g side v
  letI : DecidablePred (candidates p g side) :=
    inferInstanceAs (DecidablePred (p.cutCandidates (excluded g A y) (rungeColliders g A y) side))
  letI : DecidablePred K := fun v => by dsimp only [K]; infer_instance
  letI := decidableHeadsPath (properBackdoor g A y) K
  let test := p.hiddenCut side ∧ ∃ n w, excluded g A y n ∧ roots g A y w ∧ candidates p g side n ∧
    ∃ inside, ColliderPath (properBackdoor g A y) K n true w true inside
  have iff : test ↔ ViolationAt p g side := by
    constructor
    · rintro ⟨cut, n, w, exc, root, chosen, inside, path⟩
      exact ⟨cut, n, w, inside, exc, root, chosen, path⟩
    · rintro ⟨cut, n, w, inside, exc, root, chosen, path⟩
      exact ⟨cut, n, w, exc, root, chosen, inside, path⟩
  letI : Decidable test := by dsimp only [test]; infer_instance
  exact decidable_of_iff test iff

end NPAdjustment.JointCutDecisions
