import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryFailureKernelCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryCutBucket
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinarySuccessExpression
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizationSupport
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedLocalCriterion

/-!
# Necessity of the ordinary kernel for one response per vertex

A factor has an arbitrary parent input vector for each retained vertex.
Only the actual parents of that vertex read the vector. The proof works
with name-preserving finite domains and positive real-weight models.
-/

namespace CtfLean.Ordinary

open BowDownward LatentProjection MSeparation LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open Congruence ComparisonCongruence NormalizedComponentAtoms CanonicalTermDAG
open RealWeights UniformEvidenceReduction TermRatioSemantics RationalFailureCounterpairs
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open FullPrimitiveWorldSemantics PAGStandardAugmentation PAGUnnestedNormalizationSupport
open PAGOrdinaryKernelHedgeCounterpair PAGOrdinaryFailureKernelCounterpair
open PAGOrdinaryCutBucket PAGOrdinaryInvisibleCrossing PAGOrdinarySuccessAgreement
open PAGOrdinaryIDPFailureTrace PAGOrdinaryIDPExecution PAGOrdinaryBranchChecks
open PAGOrdinarySuccessExpression PAGOrdinaryBoundaryRemoval PAGSemanticCircleBuckets
open PAGVisibleColliderTransfer PAGRootedCompletion

variable {V : Type} {Name : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

noncomputable def factorMass (alphabet : NamedAlphabet Name)
    (model : PositiveModel.{0,0} alphabet.carrier graph bidirected)
    (target : Finset V) (p : V → Valuation Name) (t : Valuation Name) : ℝ :=
  mass model.law (fun u => ∀ x ∈ target,
    model.mechanism.toModel.mechanism x u (fun y _ => alphabet.interpret y (p x y)) =
      alphabet.interpret x (t x))

/-- The two diagrams can differ, as can their state spaces. -/
def FactorIdentified (reference : Diagram V) (target : Finset V)
    (p : V → Valuation Name) (t : Valuation Name) : Prop :=
  ∀ (alphabet : NamedAlphabet Name), NamesPreserved alphabet →
    ∀ (g h : WorldTerms.Graph V) (b c : V → V → Prop),
    DiagramInClass reference g b → DiagramInClass reference h c →
    ∀ (first : PositiveModel.{0,0} alphabet.carrier g b)
      (second : PositiveModel.{0,0} alphabet.carrier h c),
    observedMass first.mechanism.toModel first.law = observedMass second.mechanism.toModel second.law →
      factorMass alphabet first target p t = factorMass alphabet second target p t

/-- Restrict comparisons to models realized by independent finite roots. -/
def PrimitiveIdentified (reference : Diagram V) (target : Finset V)
    (p : V → Valuation Name) (t : Valuation Name) : Prop :=
  ∀ (alphabet : NamedAlphabet Name), NamesPreserved alphabet →
    ∀ (g h : WorldTerms.Graph V) (b c : V → V → Prop),
    DiagramInClass reference g b → DiagramInClass reference h c →
    ∀ (first : PositiveModel.{0,0} alphabet.carrier g b)
      (second : PositiveModel.{0,0} alphabet.carrier h c),
    Nonempty (CliqueRootRecording.Presentation first) →
    Nonempty (CliqueRootRecording.Presentation second) →
    observedMass first.mechanism.toModel first.law = observedMass second.mechanism.toModel second.law →
      factorMass alphabet first target p t = factorMass alphabet second target p t

def factorAtom (graph : WorldTerms.Graph V) (p : V → Valuation Name) (t : Valuation Name)
    (x : V) : TermAtom Name graph :=
  ⟨x, .mechanism x (fun y _ => .constant y (p x y)), t x⟩

noncomputable def factorAtoms (graph : WorldTerms.Graph V) (target : Finset V)
    (p : V → Valuation Name) (t : Valuation Name) : List (TermAtom Name graph) :=
  target.toList.map (factorAtom graph p t)

theorem factor_event {State : Type} (model : Model Name State graph) (u : State)
    (target : Finset V) (p : V → Valuation Name) (t : Valuation Name) :
    termEventHolds model u (factorAtoms graph target p t) ↔
      ∀ x ∈ target, model.mechanism x u (fun y _ => p x y) = t x := by
  constructor
  · intro holds x hx
    exact holds (factorAtom graph p t x) (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
  · intro h atom member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact h x (Finset.mem_toList.mp hx)

theorem factor_consistent (graph : WorldTerms.Graph V) (target : Finset V)
    (p : V → Valuation Name) (t : Valuation Name) :
    ¬ Inconsistent (factorAtoms graph target p t) := by
  let model : Model Name Unit graph := ⟨fun x _ _ => t x⟩
  intro bad
  exact not_holds_of_inconsistent model () bad
    ((factor_event model () target p t).mpr (fun _ _ => rfl))

theorem term_probability_eq_factor (alphabet : NamedAlphabet Name)
    (model : PositiveModel.{0,0} alphabet.carrier graph bidirected)
    (target : Finset V) (p : V → Valuation Name) (t : Valuation Name) :
    termProbability model ((factorAtoms graph target p t).map (renameAtom alphabet.interpret)) =
      factorMass alphabet model target p t := by
  have renamed : (factorAtoms graph target p t).map (renameAtom alphabet.interpret) =
      factorAtoms graph target (fun x y => alphabet.interpret y (p x y))
        (fun x => alphabet.interpret x (t x)) := by
    unfold factorAtoms
    rw [List.map_map]
    rfl
  rw [renamed]
  unfold termProbability factorMass
  apply congrArg (mass model.law)
  funext u
  exact propext (factor_event model.mechanism.toModel u _ _ _)

/-- The normalized term support is exactly the retained set. The inputs
are constants and never introduce an additional mechanism. -/
theorem factor_support [Fintype V] (graph : WorldTerms.Graph V) (target : Finset V)
    (p : V → Valuation Name) (t : Valuation Name) (x : V) :
    HasNode (blockAtoms (factorAtoms graph target p t) (fun _ => True)) x ↔ x ∈ target := by
  rw [normalized_support_eq_original_support (factor_consistent graph target p t)]
  constructor
  · rintro ⟨args, atom, listed, below⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp listed
    rcases below with sub | label
    · change Subterm (.mechanism v (fun y _ => .constant y (p v y))) (.mechanism x args) at sub
      cases sub with
      | root => exact Finset.mem_toList.mp hv
      | argument _ _ nested => cases nested
    · cases label
  · intro hx
    exact ⟨_, factorAtom graph p t x, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩,
      .inl (.root _)⟩

variable {reference : Diagram V} {target : Finset V}
variable {p : V → Valuation Name} {t : Valuation Name}

theorem primitive_of_identified (hid : FactorIdentified reference target p t) :
    PrimitiveIdentified reference target p t :=
  fun a inj g h b c gh hh first second _ _ => hid a inj g h b c gh hh first second

/-- Checking the factor on a fixed compatible diagram forces all parts of
the structural test. A rejected term event has a rational counterpair. -/
theorem structural_of_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (hid : PrimitiveIdentified reference target p t) (member : DiagramInClass reference graph bidirected) :
    StructuralSuccess (factorAtoms graph target p t) bidirected (observationMenu : Unit → List V) := by
  classical
  by_contra failed
  obtain ⟨mag, valid, equiv, compatible⟩ := member
  obtain ⟨alphabet, preserved, first, second, ⟨rootsA, _⟩, ⟨rootsB, _⟩, _, _, same, diff⟩ :=
    rejected_structural_query_has_rational_counterpair observationMenu bidirected
      compatible.symmetric (factorAtoms graph target p t) failed
  have observed := congrFun same ()
  unfold RealWeights.supplied observationMenu at observed
  have scope : (fun x => x ∈ (Finset.univ : Finset V).toList) = (· ∈ (Finset.univ : Finset V)) :=
    funext fun _ => propext Finset.mem_toList
  rw [scope, full_kernel_is_observation, full_kernel_is_observation] at observed
  have inClass : DiagramInClass reference graph bidirected := ⟨mag, valid, equiv, compatible⟩
  apply diff
  rw [term_probability_eq_factor, term_probability_eq_factor]
  exact hid alphabet preserved graph graph bidirected bidirected inClass inClass first second
    ⟨rootsA⟩ ⟨rootsB⟩ observed

/-- In particular, every retained district is observationally intrinsic.
This conclusion is independent of the chosen input vectors. -/
theorem intrinsic_of_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (hid : PrimitiveIdentified reference target p t) (member : DiagramInClass reference graph bidirected)
    (block : V → Prop) (district : District (ambient graph bidirected) (· ∈ target) block) :
    IsSuppliedIntrinsic graph bidirected (observationMenu : Unit → List V) block := by
  obtain ⟨_, _, _, available⟩ := (structural_of_primitive hid member).resolve_left
    (factor_consistent graph target p t)
  have support : HasNode (blockAtoms (factorAtoms graph target p t) (fun _ => True)) = (· ∈ target) :=
    funext fun x => propext (factor_support graph target p t x)
  exact available block (support.symm ▸ district)

/-- On each fixed diagram this gives agreement of the ordinary kernel at
every row. The domains used here need not interpret the factor's names. -/
theorem kernel_same_diagram_of_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (hid : PrimitiveIdentified reference target p t) (member : DiagramInClass reference graph bidirected)
    {Value : V → Type} [∀ v, Fintype (Value v)]
    (first second : PositiveModel.{0,0} Value graph bidirected)
    (observed : observedMass first.mechanism.toModel first.law =
      observedMass second.mechanism.toModel second.law) :
    kernelMass first.mechanism.toModel first.law (· ∈ target) =
      kernelMass second.mechanism.toModel second.law (· ∈ target) := by
  classical
  funext row
  let alphabet : NamedAlphabet Value := ⟨Value, fun _ => inferInstance, row, fun _ => id⟩
  have sources (q : Unit) (v : Valuation Value) :
      kernelMass first.mechanism.toModel first.law (fun x => x ∈ observationMenu q) v =
        kernelMass second.mechanism.toModel second.law (fun x => x ∈ observationMenu q) v := by
    have scope : (fun x => x ∈ observationMenu q) = (· ∈ (Finset.univ : Finset V)) :=
      funext fun _ => propext Finset.mem_toList
    rw [scope, full_kernel_is_observation, full_kernel_is_observation, observed]
  obtain ⟨entries, complete⟩ := NamedLocalCriterion.finite_enumerated V
  obtain ⟨blocks, actual, cover, separated⟩ :=
    districts_exist entries complete (ambient graph bidirected) (· ∈ target)
  have equal (block : V → Prop) (present : block ∈ blocks) :
      kernelMass first.mechanism.toModel first.law block row =
        kernelMass second.mechanism.toModel second.law block row :=
    intrinsic_kernel_eq_of_supplied_eq observationMenu ⟨entries, complete⟩
      (NamedLocalCriterion.referenceValues alphabet) first.mechanism second.mechanism
      first.law second.law first.independent second.independent first.positive second.positive
      sources (intrinsic_of_primitive hid member block (actual block present)) row
  rw [← cover, kernelMass_factorization first.mechanism first.law bidirected first.independent _ separated,
    kernelMass_factorization second.mechanism second.law bidirected second.independent _ separated]
  exact congrArg List.prod (List.map_congr_left equal)

private theorem no_counterpair [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (hid : PrimitiveIdentified reference target p t) :
    ¬ ∃ (g : WorldTerms.Graph V) (b : V → V → Prop),
      DiagramInClass reference g b ∧ SameDiagramKernelCounterpair g b Name target t := by
  rintro ⟨g, b, member, alphabet, _, first, second, observed, diff⟩
  exact diff (congrFun (kernel_same_diagram_of_primitive hid member first second observed)
    (fun x => alphabet.interpret x (t x)))

theorem whole_of_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (valid : BaseMAG reference) (hid : PrimitiveIdentified reference target p t) :
    IsWhole (bucketOf reference) target := by
  by_contra splits
  exact no_counterpair hid (cut_bucket_has_same_diagram_kernel_counterpair valid
    (NamedLocalCriterion.finite_enumerated V) target splits t)

theorem visible_of_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (valid : BaseMAG reference) (hid : PrimitiveIdentified reference target p t)
    {source child : V} (outside : source ∉ target) (inside : child ∈ target)
    (edge : possibleParent reference source child) : InvariantVisibility reference source child := by
  by_contra hidden
  exact no_counterpair hid (actual_invisible_crossing_gives_same_diagram_kernel_counterpair
    valid (NamedLocalCriterion.finite_enumerated V) target (whole_of_primitive valid hid)
    t outside inside edge hidden)

/-- The fixed factor excludes failure of the full-to-target call. -/
theorem failure_excludes_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    [DecidableEq (Quotient (circleSetoid reference))]
    (valid : BaseMAG reference)
    (failed : IdentifyFailureTrace reference (bucketOf reference) Finset.univ target) :
    ¬ PrimitiveIdentified reference target p t := by
  intro hid
  exact no_counterpair hid (actual_ordinary_IDP_failure_has_same_diagram_kernel_counterpair
    valid (NamedLocalCriterion.finite_enumerated V) target (whole_of_primitive valid hid) t failed)

theorem execute_of_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    [DecidableEq (Quotient (circleSetoid reference))]
    (valid : BaseMAG reference) (hid : PrimitiveIdentified reference target p t)
    (tests : PairTests reference) :
    execute tests (bucketOf reference) Finset.univ target = true := by
  cases result : execute tests (bucketOf reference) Finset.univ target with
  | true => rfl
  | false =>
    have failed := (execute_has_traces tests (Finset.subset_univ target)
      (fun _ _ _ _ => Finset.mem_univ _) (whole_of_primitive valid hid)).2 result
    exact (failure_excludes_primitive valid failed hid).elim

theorem structural_of_identified [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (hid : FactorIdentified reference target p t) (member : DiagramInClass reference graph bidirected) :
    StructuralSuccess (factorAtoms graph target p t) bidirected (observationMenu : Unit → List V) :=
  structural_of_primitive (primitive_of_identified hid) member

theorem intrinsic_of_identified [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (hid : FactorIdentified reference target p t) (member : DiagramInClass reference graph bidirected)
    (block : V → Prop) (district : District (ambient graph bidirected) (· ∈ target) block) :
    IsSuppliedIntrinsic graph bidirected (observationMenu : Unit → List V) block :=
  intrinsic_of_primitive (primitive_of_identified hid) member block district

theorem whole_of_identified [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (valid : BaseMAG reference) (hid : FactorIdentified reference target p t) :
    IsWhole (bucketOf reference) target :=
  whole_of_primitive valid (primitive_of_identified hid)

theorem visible_of_identified [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (valid : BaseMAG reference) (hid : FactorIdentified reference target p t)
    {source child : V} (outside : source ∉ target) (inside : child ∈ target)
    (edge : possibleParent reference source child) : InvariantVisibility reference source child :=
  visible_of_primitive valid (primitive_of_identified hid) outside inside edge

theorem failure_excludes_factor [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    [DecidableEq (Quotient (circleSetoid reference))]
    (valid : BaseMAG reference)
    (failed : IdentifyFailureTrace reference (bucketOf reference) Finset.univ target) :
    ¬ FactorIdentified reference target p t :=
  fun hid => failure_excludes_primitive valid failed (primitive_of_identified hid)

theorem execute_of_identified [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    [DecidableEq (Quotient (circleSetoid reference))]
    (valid : BaseMAG reference) (hid : FactorIdentified reference target p t)
    (tests : PairTests reference) :
    execute tests (bucketOf reference) Finset.univ target = true :=
  execute_of_primitive valid (primitive_of_identified hid) tests

/-- This kernel assertion quantifies over all finite value domains, all
rows, and pairs of possibly different diagrams in the reference class. -/
def KernelIdentified (reference : Diagram V) (target : Finset V) : Prop :=
  ∀ (Value : V → Type) [∀ v, Fintype (Value v)],
    ∀ (g h : WorldTerms.Graph V) (b c : V → V → Prop),
    DiagramInClass reference g b → DiagramInClass reference h c →
    ∀ (first : PositiveModel.{0,0} Value g b) (second : PositiveModel.{0,0} Value h c),
    observedMass first.mechanism.toModel first.law = observedMass second.mechanism.toModel second.law →
      kernelMass first.mechanism.toModel first.law (· ∈ target) =
        kernelMass second.mechanism.toModel second.law (· ∈ target)

/-- Exact tests exist for every finite input. This definition is used only
to obtain the evaluator, not to make a running-time claim. -/
noncomputable def semanticTests [Fintype V] (reference : Diagram V) : PairTests reference := by
  classical
  exact ⟨Finset.univ.toList, fun x => Finset.mem_toList.mpr (Finset.mem_univ x),
    fun x y => decide (possibleParent reference x y),
    fun scope x y => decide (PAGParallelPrefixPc.PcRelated reference (· ∈ scope) x y),
    fun _ _ => decide_eq_true_iff, fun _ _ _ => decide_eq_true_iff⟩

/-- A successful execution supplies one numerical evaluator for the full
kernel, with no dependency on the actual diagram or on its model. -/
theorem kernel_of_execution [Fintype V] [DecidableEq V]
    [DecidableEq (Quotient (circleSetoid reference))]
    (valid : BaseMAG reference) (tests : PairTests reference) (whole : IsWhole (bucketOf reference) target)
    (passed : execute tests (bucketOf reference) Finset.univ target = true) :
    KernelIdentified reference target := by
  intro Value _ g h b c gIn hIn first second observed
  obtain ⟨evaluate, correct⟩ := actual_execute_true_has_observational_evaluator.{0}
    (Value := Value) tests valid (NamedLocalCriterion.finite_enumerated V) target whole passed
  have computes (d : WorldTerms.Graph V) (e : V → V → Prop)
      (inside : DiagramInClass reference d e) (model : PositiveModel.{0,0} Value d e) :
      evaluate (observedMass model.mechanism.toModel model.law) =
        kernelMass model.mechanism.toModel model.law (· ∈ target) := by
    obtain ⟨mag, good, same, legal⟩ := inside
    refine correct ⟨d.parent, e⟩ mag good (LEGMarkSelection.MarkovEquivalent.symm same) legal
      d model.State (fun _ _ => Iff.rfl) model.mechanism model.law ?_ model.positive
    intro a z separate
    exact model.independent a z ⟨separate.1, fun x y hx hy =>
      ⟨fun f => (separate.2 x y hx hy).1 (.inl f), fun f => (separate.2 x y hx hy).2 (.inl f)⟩⟩
  exact (computes g b gIn first).symm.trans
    ((congrArg evaluate observed).trans (computes h c hIn second))

/-- The ordinary kernel is a necessary condition for identification of a
single specified factor. No assignment or boundary tests are hypotheses. -/
theorem kernel_of_primitive [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (valid : BaseMAG reference) (hid : PrimitiveIdentified reference target p t) :
    KernelIdentified reference target := by
  classical
  exact kernel_of_execution valid (semanticTests reference) (whole_of_primitive valid hid)
    (execute_of_primitive valid hid _)

theorem kernel_of_identified [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)]
    (valid : BaseMAG reference) (hid : FactorIdentified reference target p t) :
    KernelIdentified reference target :=
  kernel_of_primitive valid (primitive_of_identified hid)

private theorem kernel_excludes_pair (identified : KernelIdentified reference target) :
    ¬ ∃ (g : WorldTerms.Graph V) (b : V → V → Prop),
      DiagramInClass reference g b ∧
      SameDiagramKernelCounterpair g b (fun _ => Unit) target (fun _ => ()) := by
  rintro ⟨g, b, member, alphabet, _, first, second, observed, diff⟩
  exact diff (congrFun (identified alphabet.carrier g g b b member member first second observed)
    (fun x => alphabet.interpret x ()))

/-- The second part of the necessity lemma also holds with ordinary
kernel identification alone. -/
theorem boundary_of_kernel [Fintype V] [DecidableEq V]
    (valid : BaseMAG reference) (identified : KernelIdentified reference target) :
    IsWhole (bucketOf reference) target ∧
      ∀ x y, x ∉ target → y ∈ target → possibleParent reference x y →
        InvariantVisibility reference x y := by
  have finite := NamedLocalCriterion.finite_enumerated V
  have whole : IsWhole (bucketOf reference) target := by
    by_contra split
    exact kernel_excludes_pair identified
      (cut_bucket_has_same_diagram_kernel_counterpair valid finite target split (fun _ => ()))
  refine ⟨whole, ?_⟩
  intro x y out kept edge
  by_contra hidden
  exact kernel_excludes_pair identified
    (actual_invisible_crossing_gives_same_diagram_kernel_counterpair valid finite target whole
      (fun _ => ()) out kept edge hidden)

#print axioms factor_event
#print axioms factor_consistent
#print axioms term_probability_eq_factor
#print axioms factor_support
#print axioms primitive_of_identified
#print axioms structural_of_primitive
#print axioms intrinsic_of_primitive
#print axioms kernel_same_diagram_of_primitive
#print axioms no_counterpair
#print axioms whole_of_primitive
#print axioms visible_of_primitive
#print axioms failure_excludes_primitive
#print axioms execute_of_primitive
#print axioms structural_of_identified
#print axioms intrinsic_of_identified
#print axioms whole_of_identified
#print axioms visible_of_identified
#print axioms failure_excludes_factor
#print axioms execute_of_identified
#print axioms kernel_of_execution
#print axioms kernel_of_primitive
#print axioms kernel_of_identified
#print axioms kernel_excludes_pair
#print axioms boundary_of_kernel

end CtfLean.Ordinary
