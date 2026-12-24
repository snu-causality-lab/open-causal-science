import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRepeatedRows
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGBucketReachability

/-! The ordinary-kernel failure in Appendix G supplies two rooted
c-forests. Retaining the inner one in the normalized parallel event
preserves the obstruction, even though its mechanism set may shrink. -/

namespace CtfLean.PAGParallelHedgeTransfer

open WorldTerms Congruence NormalizedComponentAtoms CanonicalTermDAG
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open PAGParallelAncestry PAGParallelNormalization PAGParallelRepeatedRows PAGKnownDiagramWorlds
open RationalFailureCounterpairs FullPrimitiveWorldSemantics PAGBucketReachability

variable {V : Type}

/-- The parts of a hedge's inner and outer rooted c-forests needed for
the intrinsic-district obstruction. Each path is within its given forest. -/
structure HedgeForests (graph : IntrinsicSinks.Graph V) (inner outer roots : V → Prop) : Prop where
  nonemptyRoots : ∃ r, roots r
  rootsInInner : ∀ r, roots r → inner r
  innerInOuter : ∀ x, inner x → outer x
  outerDirected : ∀ x, outer x → ∃ r, roots r ∧ ReachWithin graph.directed outer x r
  innerSpouses : ∀ x y, inner x → inner y → Walk (biEdge graph inner) x y
  outerSpouses : ∀ x y, outer x → outer y → Walk (biEdge graph outer) x y

private theorem lift_bidirected_walk {G : IntrinsicSinks.Graph V} {small large : V → Prop} {x y : V}
    (includes : ∀ a, small a → large a) (walk : Walk (biEdge G small) x y) :
    Walk (biEdge G large) x y :=
  walk.lift (fun ⦃s t⦄ edge => ⟨includes s edge.1, includes t edge.2.1, edge.2.2⟩)

private theorem fixing_preserves_outer_forest {G : IntrinsicSinks.Graph V}
    {inner outer roots start final : V → Prop} {steps : List V}
    (hedge : HedgeForests G inner outer roots) (fixes : FixSeq G start steps final) :
    (∀ x, final x → start x) ∧
      ((∀ x, outer x → start x) → (∀ r, roots r → final r) → ∀ x, outer x → final x) := by
  classical
  induction fixes with
  | nil => exact ⟨fun _ stays => stays, fun whole _ => whole⟩
  | @cons current fixed rest final canFix later inductionHypothesis =>
    refine ⟨fun x remains => (inductionHypothesis.1 x remains).1, ?_⟩
    intro whole keepRoots
    have outside : ¬ outer fixed := by
      intro inOuter
      obtain ⟨r, root, directed⟩ := hedge.outerDirected fixed inOuter
      have outerRoot := hedge.innerInOuter r (hedge.rootsInInner r root)
      have directedWithin : Walk (arrow G current) fixed r :=
        directed.2.lift (fun ⦃_ y⦄ edge => ⟨edge.1, whole y edge.2⟩)
      have spouses := lift_bidirected_walk whole (hedge.outerSpouses fixed r inOuter outerRoot)
      have equals := canFix.2 directedWithin spouses
      have persists : final fixed := equals.symm ▸ keepRoots r root
      exact (inductionHypothesis.1 fixed persists).2 rfl
    exact inductionHypothesis.2
      (fun x inOuter => ⟨whole x inOuter, fun same => outside (same ▸ inOuter)⟩) keepRoots

/-- Any observationally intrinsic district containing the inner forest
would also contain the outer forest, which reaches its retained roots. -/
theorem surviving_inner_hedge_excludes_intrinsic_district [Fintype V]
    {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
    {initial inner outer roots : V → Prop}
    (hedge : HedgeForests (ambient graph bidirected) inner outer roots)
    (keepInner : ∀ x, inner x → initial x) (loseOuter : ∃ x, outer x ∧ ¬ initial x) :
    ∃ block, District (ambient graph bidirected) initial block ∧
      ¬ IsSuppliedIntrinsic graph bidirected (observationMenu : Unit → List V) block := by
  obtain ⟨r, root⟩ := hedge.nonemptyRoots
  obtain ⟨lost, inOuter, notInitial⟩ := loseOuter
  have rInner := hedge.rootsInInner r root
  let G := ambient graph bidirected
  let block : V → Prop := fun x => initial x ∧ Walk (biEdge G initial) r x
  refine ⟨block, ⟨r, keepInner r rInner, fun _ => Iff.rfl⟩, ?_⟩
  have includesInner (x : V) (there : inner x) : block x :=
    ⟨keepInner x there, lift_bidirected_walk keepInner (hedge.innerSpouses r x rInner there)⟩
  rintro ⟨experiment, steps, final, fixes, center, _, district⟩
  have finalRoots (r : V) (root : roots r) : final r :=
    ((district r).mp (includesInner r (hedge.rootsInInner r root))).1
  have startAll (x : V) (_ : outer x) : x ∈ (observationMenu experiment : List V) := by
    simp [observationMenu]
  have finalOuter := (fixing_preserves_outer_forest hedge fixes).2 startAll finalRoots
  have rDistrict := (district r).mp (includesInner r rInner)
  have toLost := lift_bidirected_walk finalOuter
    (hedge.outerSpouses r lost (hedge.innerInOuter r rInner) inOuter)
  exact notInitial ((district lost).mpr ⟨finalOuter lost inOuter, rDistrict.2.trans toLost⟩).1

variable [DecidableEq V] [Fintype V] {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat}
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable (query : ParallelQuery Name k)

local notation "Original" => originalAtoms (graph := graph) query
local notation "Normal" => blockAtoms Original (fun _ => True)

theorem actual_hedge_gives_original_parallel_counterpair
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
    {inner outer roots : V → Prop} (hedge : HedgeForests (ambient graph bidirected) inner outer roots)
    (keepInner : ∀ s, inner s → ReachWithin graph.parent (· ≠ query.treatment) s query.outcome)
    (loseOuter : ∃ s, outer s ∧ ¬ ReachWithin graph.parent (· ≠ query.treatment) s query.outcome) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have head : compileAtom graph query.plan query.atom =
      targetAtom (.mechanism query.outcome (fun p _ => compile graph query.plan (Fin.last k) p))
        query.outcomeValue := by
    unfold compileAtom ParallelQuery.atom
    simp only
    rw [compile, query.receiver_outcome_unassigned]
  have consistent : ¬ Inconsistent Original := by
    simp only [originalAtoms, head]
    exact singleton_mechanism_consistent _ query.outcomeValue
  obtain ⟨lost, isOuter, absent⟩ := loseOuter
  have intoNormal (s : V) (inInner : inner s) : HasNode Normal s :=
    (normalized_nodes_iff_ancestry query s).mpr (keepInner s inInner)
  obtain ⟨block, district, unavailable⟩ :=
    surviving_inner_hedge_excludes_intrinsic_district hedge intoNormal
      ⟨lost, isOuter, fun present => absent ((normalized_nodes_iff_ancestry query lost).mp present)⟩
  apply of_observational_term_counterpair symmetric loopless query.plan [query.atom]
  apply rejected_structural_query_has_rational_counterpair observationMenu bidirected symmetric Original
  rintro (inconsistent | ⟨_, _, _, allAvailable⟩)
  · exact consistent inconsistent
  · exact unavailable (allAvailable block district)

/-- The selected sources of the ordinary failure are kept unchanged.
Every inner node survives in the original parallel event, while a node
outside possible ancestry stays outside the exact normalized term. -/
theorem ordinary_failure_hedge_transfers_to_original_parallel_event
    {Bucket : Type} {bucket : V → Bucket} {possible : V → V → Prop} {selected : V → Prop}
    (orientation : BucketOrientation bucket possible graph.parent selected)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
    {inner outer roots : V → Prop} (hedge : HedgeForests (ambient graph bidirected) inner outer roots)
    (innerSelected : ∀ x, inner x → selected x)
    (innerPossible : ∀ s, inner s → ReachWithin possible (· ≠ query.treatment) s query.outcome)
    (outerOutside : ∃ s, outer s ∧ ¬ ReachWithin possible (· ≠ query.treatment) s query.outcome) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  apply actual_hedge_gives_original_parallel_counterpair query symmetric loopless hedge
  · exact fun s inside => selected_reachability orientation (innerSelected s inside) (innerPossible s inside)
  · obtain ⟨s, outside, impossible⟩ := outerOutside
    exact ⟨s, outside, fun directed =>
      impossible ⟨directed.1, directed.2.lift (fun ⦃p x⦄ edge => ⟨restricts p x edge.1, edge.2⟩)⟩⟩

#print axioms surviving_inner_hedge_excludes_intrinsic_district
#print axioms actual_hedge_gives_original_parallel_counterpair
#print axioms ordinary_failure_hedge_transfers_to_original_parallel_event

end CtfLean.PAGParallelHedgeTransfer
