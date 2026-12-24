import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Assignment
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Ordinary
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedContextFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DistrictFiniteBlocks
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleBlockCounterpair

/-!
# Theorem 1, necessity of the two assignment checks

One fixed response per retained variable. The graph argument produces
a disagreement between two coordinates read within one actual district.
The probabilistic argument perturbs that district in a single compatible
diagram and preserves the full, positive observational distribution.
-/

namespace Mec.CtfMec.FactorId.Conflicts

open Mec LabLean.Bridge.MecCtf Mec.CtfMec.FactorId.Assignment
open CtfLean
open BowDownward LatentProjection AridInducingPaths
open PAGRootedCompletion PAGSemanticCircleBuckets PAGUnnestedRetainedDiagram
open PAGUnnestedPrefixContexts PAGActualBucketSimplicial PAGParallelSelectedPcSource
open PAGBucketReachability PAGStandardAugmentation PAGParallelOrientedRows
open PAGParallelActiveRoutes PAGOrdinaryBoundaryRemoval PAGUnnestedConflictPath
open PAGUnnestedSelectedPcSources PAGParallelPcConflict InvariantMarkBalance
open P1FromOrientationSupport OrientationRuleSaturation SaturatedArrowheadCompleteness
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource FiniteExogenous WorldTerms
open private CircleAdj from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private uniform_heads from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Assignment
open Mec.PMGVis

variable {n : ℕ} {P : PMG n} {M0 : ADMG n} {X : Fin n → Type}
  {T : Finset (Fin n)} {rank : BucketRank (diagram M0)}
  {p : Fin n → ∀ i, X i} {t : ∀ i, X i}

/-- At its own coordinate a response specifies an output. At any
parent coordinate it specifies the argument of its equation. -/
def requested (p : Fin n → ∀ i, X i) (t : ∀ i, X i) (w x : Fin n) : X w :=
  if x = w then t w else p x w

/-- The two responses lie in a single district of the graph induced on T.
Either can be the output of w itself. All arrows here are actual. -/
def DistrictClash (reference : Diagram (Fin n)) (T : Finset (Fin n))
    (p : Fin n → ∀ i, X i) (t : ∀ i, X i) : Prop :=
  ∃ (g : WorldTerms.Graph (Fin n)) (bi : Fin n → Fin n → Prop), DiagramInClass reference g bi ∧
    ∃ w a b, a ∈ T ∧ b ∈ T ∧ (a = w ∨ g.parent w a) ∧ (b = w ∨ g.parent w b) ∧
      requested p t w a ≠ requested p t w b ∧
      Walk (biEdge (ambient g bi) (· ∈ T)) a b

private theorem finite_vertices (n : ℕ) : Enumerated (Fin n) :=
  ⟨List.finRange n, fun a => by simp⟩

private theorem balance_of_pag (hP : IsPAG P M0) : InvariantHeadBalance (diagram M0) := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  exact invariant_head_balance_of_orientation_support valid (finite_vertices n)
    (exhausted_arrowhead_completeness_supplies_orientation_support valid (finite_vertices n)
      (finite_MAG_exhausted_arrowhead_complete valid (finite_vertices n)))

private theorem internal_bow (hP : IsPAG P M0) (order : Ordered rank) {a b : Fin n}
    (same : bucketOf (diagram M0) a = bucketOf (diagram M0) b)
    (edge : possibleParent (diagram M0) a b) :
    ∃ (g : WorldTerms.Graph (Fin n)) (bi : Fin n → Fin n → Prop), DiagramInClass (diagram M0) g bi ∧
      g.parent a b ∧ bi a b ∧
      ∀ w x, bucketOf (diagram M0) w ≠ bucketOf (diagram M0) x →
        possibleParent (diagram M0) w x → g.parent w x := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have finite := finite_vertices n
  have balance := balance_of_pag hP
  have membership := semantic_buckets_have_exact_circle_adjacencies valid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid finite balance
  have spouses := semantic_buckets_have_uniform_external_spouses valid finite balance
  obtain ⟨g,standard,orientation⟩ := standard_orientations_of_bucket_marks valid
    (CtfLean.LEGSeedFromPAG.valid_circle_completion valid finite) membership
    (actual_circle_buckets_have_two_simplicial_vertices valid finite) rank order incoming
    (· = a) (singleton_one_per_bucket (bucketOf (diagram M0)) a)
  have arrow : g.parent a b := (orientation.internal a b same edge).resolve_right
    (orientation.chosenSource b a rfl same.symm)
  have invisible := internal_possible_parent_is_invisible membership a b same edge
  obtain ⟨bi,member,spouse⟩ := standard_selected_augmentation valid membership spouses
    g (· = a) standard orientation a b rfl invisible arrow
  exact ⟨g,bi,member,arrow,spouse,fun w x out => orientation.outside w x x out rfl⟩

/-- A bucket order on T only. The labels outside T can be arbitrary.
The graph used for the witness will have its own global completion. -/
structure RetainedOrder (reference : Diagram (Fin n)) (T : Finset (Fin n))
    (β : Fin n → ℕ) : Prop where
  buckets : ∀ x y, x ∈ T → y ∈ T → (bucketOf reference x = bucketOf reference y ↔ β x = β y)
  before : ∀ x y, x ∈ T → y ∈ T → possibleParent reference x y → β x ≤ β y

private theorem restrict_rank (distinct : Function.Injective rank) (order : Ordered rank)
    (T : Finset (Fin n)) : RetainedOrder (diagram M0) T (index rank) := by
  refine ⟨fun _ _ _ _ => ⟨congrArg rank, fun h => distinct h⟩,?_⟩
  intro x y _ _ edge
  by_cases same : bucketOf (diagram M0) x = bucketOf (diagram M0) y
  · exact le_of_eq (congrArg rank same)
  · exact le_of_lt (order x y edge same)

variable {β : Fin n → ℕ}

private theorem retained_path (hP : IsPAG P M0) (ord : RetainedOrder (diagram M0) T β)
    {i : ℕ} {x y : Fin n} (hx : x ∈ Jset P T β i) (hy : y ∈ Jset P T β i)
    (apart : bucketOf (diagram M0) x ≠ bucketOf (diagram M0) y) :
    PCRel P (pre T β (i+1)) x y := by
  have left := (mem_Jset_iff hP T β i x).mp hx
  have right := (mem_Jset_iff hP T β i y).mp hy
  obtain ⟨mid,path⟩ :=
    PAGParallelPrefixCoverPaths.prefix_cover_conflicts_have_single_pc_path
      (uniform_heads hP) T β i ord.buckets ord.before apart left right
  exact pcRel_of_pcRelated hP
    ⟨left.choose_spec.2.2.1,right.choose_spec.2.2.1,.inr ⟨mid,path⟩⟩

/-- Failure of the circle-input check already gives a two-vertex clash. -/
private theorem retained_circle_clash (hP : IsPAG P M0) (order : Ordered rank)
    (ord : RetainedOrder (diagram M0) T β) (bad : ¬ Check1 P T β p t) :
    DistrictClash (diagram M0) T p t := by
  unfold Check1 at bad
  push Not at bad
  obtain ⟨b,hb,a,ha,equal,arrow,diff⟩ := bad
  obtain ⟨g,bi,member,edge,spouse,_⟩ :=
    internal_bow hP order ((ord.buckets a b ha hb).mpr equal) ((possible_iff hP a b).mp arrow)
  have apart : b ≠ a := fun eq => (Nat.ne_of_lt (g.parentBefore edge)) (congrArg g.rank eq.symm)
  exact ⟨g,bi,member,a,a,b,ha,hb,.inl rfl,.inr edge,
    by simpa [requested,apart] using diff.symm, .tail (.refl _) ⟨ha,hb,.inl spouse⟩⟩

private def Needs (reference : Diagram (Fin n)) (w x : Fin n) : Prop :=
  x = w ∨ possibleParent reference w x ∧ bucketOf reference w ≠ bucketOf reference x

private theorem covered (hP : IsPAG P M0) {i : ℕ} {x : Fin n}
    (member : x ∈ Jset P T β i) : x ∈ T :=
  (Finset.mem_filter.mp ((mem_Jset_iff hP T β i x).mp member).choose_spec.2.2.1).1

private theorem rows_of_failure (hP : IsPAG P M0) (ord : RetainedOrder (diagram M0) T β)
    (whole : IsWhole (bucketOf (diagram M0)) T) {k : ℕ}
    (failed : ¬ ∃ v, Check2 P T β p t v k) :
    ∃ i w x y, x ∈ Jset P T β i ∧ y ∈ Jset P T β i ∧
      Needs (diagram M0) w x ∧ Needs (diagram M0) w y ∧ requested p t w x ≠ requested p t w y := by
  classical
  by_contra noPair
  apply failed
  have existsValue (i : ℕ) (w : Fin n) :
      ∃ value : X w, ∀ x ∈ Jset P T β i, Needs (diagram M0) w x →
        value = requested p t w x := by
    by_cases any : ∃ x ∈ Jset P T β i, Needs (diagram M0) w x
    · obtain ⟨x,hx,rx⟩ := any
      exact ⟨requested p t w x, fun y hy ry => Classical.byContradiction
        (fun h => noPair ⟨i,w,x,y,hx,hy,rx,ry,h⟩)⟩
    · exact ⟨t w, fun y hy ry => (any ⟨y,hy,ry⟩).elim⟩
  choose v hv using existsValue
  refine ⟨v, ?_⟩
  intro i _ x hx
  refine ⟨by simpa [requested] using hv i x x hx (.inl rfl), ?_⟩
  intro w parent out
  have outside : bucketOf (diagram M0) w ≠ bucketOf (diagram M0) x :=
    by
      intro same
      have xIn := covered hP hx
      have wIn := whole x w xIn same.symm
      exact out ⟨wIn,(ord.buckets w x wIn xIn).mp same⟩
  have apart : x ≠ w := fun eq => outside (congrArg _ eq.symm)
  simpa [requested,apart] using hv i w x hx (.inr ⟨(possible_iff hP w x).mp parent,outside⟩)

private theorem adjacent_difference (reference : Diagram (Fin n)) {Y : Type} (value : Fin n → Y)
    {x y : Fin n} (same : bucketOf reference x = bucketOf reference y) (diff : value x ≠ value y) :
    ∃ a b, bucketOf reference x = bucketOf reference a ∧ CircleAdj reference a b ∧ value a ≠ value b := by
  have path : Walk (CircleAdj reference) x y := Quotient.exact same
  clear same
  induction path with
  | refl => exact (diff rfl).elim
  | @tail a b head arc ih =>
    have joined : bucketOf reference x = bucketOf reference a := Quotient.sound head
    by_cases equal : value x = value a
    · exact ⟨a,b,joined,arc,fun e => diff (equal.trans e)⟩
    · exact ih equal

private theorem same_bucket_clash (hP : IsPAG P M0) (order : Ordered rank)
    (whole : IsWhole (bucketOf (diagram M0)) T) {w x y : Fin n}
    (hx : x ∈ T) (same : bucketOf (diagram M0) x = bucketOf (diagram M0) y)
    (rx : Needs (diagram M0) w x) (ry : Needs (diagram M0) w y)
    (diff : requested p t w x ≠ requested p t w y) : DistrictClash (diagram M0) T p t := by
  have input : possibleParent (diagram M0) w x ∧ bucketOf (diagram M0) w ≠ bucketOf (diagram M0) x := by
    rcases rx with equal | parent
    · rcases ry with equal' | parent'
      · exact (diff (congrArg (requested p t w) (equal.trans equal'.symm))).elim
      · exact (parent'.2 ((congrArg (bucketOf (diagram M0)) equal.symm).trans same)).elim
    · exact parent
  obtain ⟨a,b,joined,circle,differ⟩ := adjacent_difference (diagram M0) (requested p t w) same diff
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid (finite_vertices n)
    (balance_of_pag hP)
  have ab : bucketOf (diagram M0) a = bucketOf (diagram M0) b := circle_same_bucket circle
  obtain ⟨g,bi,member,_,spouse,external⟩ := internal_bow hP order ab ⟨circle.1,circle.2.2⟩
  have read (z : Fin n) (e : bucketOf (diagram M0) x = bucketOf (diagram M0) z) : g.parent w z :=
    external w z (fun h => input.2 (h.trans e.symm)) (incoming w x z input.2 e input.1)
  have ha := whole x a hx joined
  have hb := whole x b hx (joined.trans ab)
  exact ⟨g,bi,member,w,a,b,ha,hb,.inr (read a joined),.inr (read b (joined.trans ab)),differ,
    .tail (.refl _) ⟨ha,hb,.inl spouse⟩⟩

set_option maxHeartbeats 2000000 in
private theorem cross_bucket_clash (hP : IsPAG P M0) (ord : RetainedOrder (diagram M0) T β)
    (order : Ordered rank) {i : ℕ} {w x y : Fin n}
    (hx : x ∈ Jset P T β i) (hy : y ∈ Jset P T β i)
    (apart : bucketOf (diagram M0) x ≠ bucketOf (diagram M0) y)
    (rx : Needs (diagram M0) w x) (ry : Needs (diagram M0) w y)
    (diff : requested p t w x ≠ requested p t w y) : DistrictClash (diagram M0) T p t := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have finite := finite_vertices n
  have balance := balance_of_pag hP
  have marks := semantic_buckets_have_exact_circle_adjacencies valid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid finite balance
  have spouses := semantic_buckets_have_uniform_external_spouses valid finite balance
  obtain ⟨middle,path,inside,_⟩ := lemma75 hP apart (retained_path hP ord hx hy apart)
  obtain ⟨g,mag,good,equiv,parents,orientation,actualPath⟩ :=
    one_standard_MAG_realizes_hard_event_pc_path valid finite marks incoming spouses rank order path
  let active := fun z => z ∈ pathVertices x y middle ∧ z ∈ pre T β (i + 1)
  have starts : active x := ⟨List.mem_cons_self,inside x List.mem_cons_self⟩
  have stop : y ∈ pathVertices x y middle := by simp [pathVertices]
  have stops : active y := ⟨stop,inside y stop⟩
  have reads {z : Fin n} (need : Needs (diagram M0) w z) : ReadsCoordinate mag w z := by
    rcases need with equal | ⟨edge,outside⟩
    · exact .inl equal
    · exact .inr (parents ▸ orientation.outside w z z outside rfl edge)
  obtain ⟨a,b,actual,compatible,actualParents,ra,rb,ha,hb,unequal,route⟩ :=
    actual_conflicting_pc_path_has_one_compatible_district good active (requested p t w)
      starts stops (reads rx) (reads ry) diff actualPath
  have shape : (⟨g.parent,actual.bidirected⟩ : Diagram (Fin n)) = actual := by
    rw [parents,← actualParents]
  have member : DiagramInClass (diagram M0) g actual.bidirected :=
    ⟨mag,good,equiv,shape.symm ▸ compatible⟩
  have kept {z : Fin n} (hz : active z) : z ∈ T := (Finset.mem_filter.mp hz.2).1
  have used {z : Fin n} (h : ReadsCoordinate mag w z) : z = w ∨ g.parent w z :=
    h.elim Or.inl (fun e => .inr (parents.symm ▸ e))
  exact ⟨g,actual.bidirected,member,w,a,b,kept ha,kept hb,used ra,used rb,unequal,
    route.lift (fun {_ _} edge => ⟨kept edge.1,kept edge.2.1,edge.2.2⟩)⟩

/-- Failure means no simultaneous assignment exists. A single bad choice
of assignments would not suffice. -/
private theorem retained_prefix_clash (hP : IsPAG P M0) (order : Ordered rank)
    (ord : RetainedOrder (diagram M0) T β) (whole : IsWhole (bucketOf (diagram M0)) T) {k : ℕ}
    (failed : ¬ ∃ v, Check2 P T β p t v k) :
    DistrictClash (diagram M0) T p t := by
  obtain ⟨_,w,x,y,hx,hy,rx,ry,diff⟩ := rows_of_failure hP ord whole failed
  by_cases same : bucketOf (diagram M0) x = bucketOf (diagram M0) y
  · exact same_bucket_clash hP order whole (covered hP hx) same rx ry diff
  · exact cross_bucket_clash hP ord order hx hy same rx ry diff

/-- Failure of the circle-input check already gives a two-vertex clash. -/
theorem circle_clash (hP : IsPAG P M0) (distinct : Function.Injective rank)
    (order : Ordered rank) (bad : ¬ Check1 P T (index rank) p t) :
    DistrictClash (diagram M0) T p t :=
  retained_circle_clash hP order (restrict_rank distinct order T) bad

/-- Failure means no simultaneous assignment exists. A single bad choice
of assignments would not suffice. -/
theorem prefix_clash (hP : IsPAG P M0) (distinct : Function.Injective rank)
    (order : Ordered rank) (whole : IsWhole (bucketOf (diagram M0)) T) {k : ℕ}
    (failed : ¬ ∃ v, Check2 P T (index rank) p t v k) :
    DistrictClash (diagram M0) T p t :=
  retained_prefix_clash hP order (restrict_rank distinct order T) whole failed

#print axioms circle_clash
#print axioms prefix_clash


open Ordinary UniformEvidenceReduction NamedLocalCriterion
open CompleteMomentLabels DistrictFiniteBlocks ControlledCumulantMap
open InvisibleBlockCounterpair KernelSemantics KernelFactorization FullPrimitiveWorldSemantics
open CliqueRootRecording RationalWitnessWeights
open scoped BigOperators

/-- Evaluate the same factor using selected rows. A response does not
read its own output as a parent because the graph is acyclic. -/
private theorem selected_eq_factor {g : WorldTerms.Graph (Fin n)} {bi : Fin n → Fin n → Prop}
    (alphabet : NamedAlphabet X) (m : RealWeights.PositiveModel.{0,0} alphabet.carrier g bi)
    (T : Finset (Fin n)) (p : Fin n → ∀ i, X i) (t : ∀ i, X i) :
    selectedMass (fun x w => alphabet.interpret w (requested p t w x)) T m =
      factorMass alphabet m T p t := by
  unfold selectedMass factorMass
  apply congrArg (mass m.law)
  funext u
  apply propext
  have input (x : Fin n) :
      (fun (w : Fin n) (_ : g.parent w x) => alphabet.interpret w (requested p t w x)) =
        (fun w _ => alphabet.interpret w (p x w)) := by
    funext w edge
    have apart : x ≠ w :=
      fun eq => (Nat.ne_of_lt (g.parentBefore edge)) (congrArg g.rank eq.symm)
    simp only [requested,ite_eq_right apart]
  have output (x : Fin n) : requested p t x x = t x := by simp [requested]
  constructor
  · intro holds x hx
    have h := holds ⟨x,hx⟩
    simpa only [input,output] using h
  · intro holds site
    simpa only [input,output] using holds site.val site.property

open Classical in
/-- The selected event requires conflicting values of one coordinate.
On every ordinary row the product of perturbation coefficients is zero.
The extra symbol is outside the interpretation of all argument values. -/
private theorem invisible_product {g : WorldTerms.Graph (Fin n)}
    (alphabet : NamedAlphabet X) [∀ x, DecidableEq (alphabet.carrier x)]
    (inj : NamesPreserved alphabet)
    (fresh : ∀ x a, alphabet.reference x ≠ alphabet.interpret x a)
    (block : Finset (Fin n)) {w a b : Fin n} (ha : a ∈ block) (hb : b ∈ block)
    (ra : a = w ∨ g.parent w a) (rb : b = w ∨ g.parent w b)
    (diff : requested p t w a ≠ requested p t w b) (row : Valuation alphabet.carrier) :
    let profiles := fun x z => alphabet.interpret z (requested p t z x)
    (∏ v : ↥block,
      (if rowAt (graph := g) row v.val = rowAt (graph := g) (profiles v.val) v.val then
        indicator (row v.val) (profiles v.val v.val) - indicator (row v.val) (alphabet.reference v.val)
        else 0 : ℝ)) = 0 := by
  classical
  let profiles := fun x z => alphabet.interpret z (requested p t z x)
  by_contra nonzero
  have forced (x : Fin n) (hx : x ∈ block) (read : x = w ∨ g.parent w x) :
      row w = profiles x w ∨ (x = w ∧ row w = alphabet.reference w) := by
    have nz : (if rowAt (graph := g) row x = rowAt (graph := g) (profiles x) x then
        indicator (row x) (profiles x x) - indicator (row x) (alphabet.reference x) else 0 : ℝ) ≠ 0 :=
      fun zero => nonzero (Finset.prod_eq_zero (Finset.mem_univ (⟨x,hx⟩ : ↥block)) zero)
    have parents : rowAt (graph := g) row x = rowAt (graph := g) (profiles x) x := by
      by_contra bad
      exact nz (ite_eq_right bad)
    rcases read with equal | edge
    · subst x
      by_cases good : row w = profiles w w
      · exact .inl good
      by_cases error : row w = alphabet.reference w
      · exact .inr ⟨rfl,error⟩
      exact (nz (by rw [ite_eq_left parents]; simp [indicator,Ne.symm good,Ne.symm error])).elim
    · exact .inl (congrFun (congrFun parents w) edge)
  rcases forced a ha ra with left | ⟨ea,left⟩ <;>
    rcases forced b hb rb with right | ⟨eb,right⟩
  · exact diff (inj w (left.symm.trans right))
  · exact fresh w (requested p t w a) (right.symm.trans left)
  · exact fresh w (requested p t w b) (left.symm.trans right)
  · exact diff (congrArg (requested p t w) (ea.trans eb.symm))

/-- Both models have finite independent root presentations with rational
weights. Every original value has a distinct name in the common domain. -/
def Counterpair (reference : Diagram (Fin n)) (T : Finset (Fin n))
    (p : Fin n → ∀ i, X i) (t : ∀ i, X i) : Prop :=
  ∃ alphabet : NamedAlphabet X, NamesPreserved alphabet ∧
    ∃ (g : WorldTerms.Graph (Fin n)) (bi : Fin n → Fin n → Prop), DiagramInClass reference g bi ∧
      ∃ first second : RealWeights.PositiveModel.{0,0} alphabet.carrier g bi,
        (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
        (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
        observedMass first.mechanism.toModel first.law = observedMass second.mechanism.toModel second.law ∧
        factorMass alphabet first T p t < factorMass alphabet second T p t

variable [∀ v, Fintype (X v)]

set_option maxHeartbeats 2000000 in
/-- A clash within a retained district yields a strict separation of
factor masses in a single compatible diagram. -/
theorem counterpair_of_clash {reference : Diagram (Fin n)}
    (clash : DistrictClash reference T p t) : Counterpair reference T p t := by
  classical
  obtain ⟨g,bi,member,w,a,b,ha,hb,ra,rb,diff,path⟩ := clash
  have symmetric : ∀ v z, bi v z → bi z v := member.choose_spec.2.2.symmetric
  let district := fun x => x ∈ T ∧ Walk (biEdge (ambient g bi) (· ∈ T)) a x
  have actual : District (ambient g bi) (· ∈ T) district := ⟨a,ha,fun _ => Iff.rfl⟩
  obtain ⟨block,mem,inside⟩ := district_as_connected_finset symmetric actual
  have inA := (mem a).mp ⟨ha,.refl _⟩
  have inB := (mem b).mp ⟨hb,path⟩
  have big : 1 < block.val.card := by
    by_contra small
    have single := Finset.card_le_one.mp (Nat.le_of_not_lt small)
    exact diff (congrArg (requested p t w) (single a inA b inB))
  let alphabet : NamedAlphabet X :=
    ⟨fun z => X z ⊕ Bool, fun _ => inferInstance, fun _ => .inr false, fun _ => Sum.inl⟩
  have inj : NamesPreserved alphabet := fun _ _ _ h => Sum.inl.inj h
  have fresh : ∀ x value, alphabet.reference x ≠ alphabet.interpret x value := by
    intro x value equal
    cases equal
  have room (x : Fin n) : 1 < Fintype.card (alphabet.carrier x) := by
    change 1 < Fintype.card (X x ⊕ Bool)
    rw [Fintype.card_sum,Fintype.card_bool]
    omega
  let _ (z : Fin n) : Fintype (ResponseTable alphabet.carrier g z) :=
    responseTableFintype (graph := g) alphabet z
  let profiles := fun x z => alphabet.interpret z (requested p t z x)
  obtain ⟨first,second,roots,roots',_,_,same,contrast⟩ :=
    rational_counterpair_of_invisible_block (graph := g) observationMenu (finite_vertices n)
      (referenceValues alphabet) (distinct_alternative alphabet room) symmetric room
      block T (fun _ h => inside _ h) big profiles alphabet.reference
      (fun v _ => fresh v (requested p t v v))
      (invisible_product alphabet inj fresh block.val inA inB ra rb diff)
  refine ⟨alphabet,inj,g,bi,member,first,second,roots,roots',?_,?_⟩
  · funext row
    have eq := congrFun (congrFun same ()) row
    rw [observational_supplied_eq roots.choose,observational_supplied_eq roots'.choose,
      fullObservation_eq,fullObservation_eq] at eq
    exact eq
  · rw [← selected_eq_factor,← selected_eq_factor]
    exact contrast

theorem failed_checks_counterpair (hP : IsPAG P M0) (distinct : Function.Injective rank)
    (order : Ordered rank) (whole : IsWhole (bucketOf (diagram M0)) T) {k : ℕ}
    (failed : ¬ (Check1 P T (index rank) p t ∧ ∃ v, Check2 P T (index rank) p t v k)) :
    Counterpair (diagram M0) T p t := by
  apply counterpair_of_clash
  by_cases first : Check1 P T (index rank) p t
  · exact prefix_clash hP distinct order whole (k := k) (fun h => failed ⟨first,h⟩)
  · exact circle_clash hP distinct order first

/-- Necessity for every injective topological rank and every finite prefix.
The ordinary cut-bucket result supplies the whole-bucket condition. -/
theorem checks_of_primitive (hP : IsPAG P M0) (distinct : Function.Injective rank)
    (order : Ordered rank) (hid : PrimitiveIdentified (diagram M0) T p t) (k : ℕ) :
    Check1 P T (index rank) p t ∧ ∃ v, Check2 P T (index rank) p t v k := by
  by_contra failed
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have whole := whole_of_primitive valid hid
  obtain ⟨alphabet,names,g,bi,member,m,m',roots,roots',eq,lt⟩ :=
    failed_checks_counterpair hP distinct order whole failed
  exact lt.ne (hid alphabet names g g bi bi member member m m' ⟨roots.choose⟩ ⟨roots'.choose⟩ eq)

theorem checks_of_identified (hP : IsPAG P M0) (distinct : Function.Injective rank)
    (order : Ordered rank) (hid : FactorIdentified (diagram M0) T p t) (k : ℕ) :
    Check1 P T (index rank) p t ∧ ∃ v, Check2 P T (index rank) p t v k :=
  checks_of_primitive hP distinct order (primitive_of_identified hid) k

/-- The ordinary kernel and both assignment tests are necessary, even
when identification only compares finite independent-root presentations. -/
theorem theorem1_necessity (hP : IsPAG P M0) (distinct : Function.Injective rank)
    (order : Ordered rank) (hid : PrimitiveIdentified (diagram M0) T p t) (k : ℕ) :
    KernelIdentified (diagram M0) T ∧ Check1 P T (index rank) p t ∧
      ∃ v, Check2 P T (index rank) p t v k :=
  ⟨kernel_of_primitive ((isMAG_iff_baseMAG hP.1.wf).mp hP.1) hid,
    checks_of_primitive hP distinct order hid k⟩

#print axioms counterpair_of_clash
#print axioms failed_checks_counterpair
#print axioms checks_of_primitive
#print axioms checks_of_identified
#print axioms theorem1_necessity

/-- Necessity for every legal ordering of the retained buckets. No
extension of this ordering to the entire PAG is required. -/
theorem retained_order_necessity (hP : IsPAG P M0)
    (ord : RetainedOrder (diagram M0) T β) (hid : PrimitiveIdentified (diagram M0) T p t)
    [DecidableEq (Quotient (circleSetoid (diagram M0)))]
    (tests : PAGOrdinaryBranchChecks.PairTests (diagram M0)) (k : ℕ) :
    IsWhole (bucketOf (diagram M0)) T ∧
      PAGOrdinaryIDPExecution.execute tests (bucketOf (diagram M0)) Finset.univ T = true ∧
      KernelIdentified (diagram M0) T ∧ Check1 P T β p t ∧ ∃ v, Check2 P T β p t v k := by
  have valid := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have whole := whole_of_primitive valid hid
  refine ⟨whole,execute_of_primitive valid hid tests,kernel_of_primitive valid hid,?_⟩
  obtain ⟨_,_,order,_⟩ := exists_order hP
  by_contra failed
  have conflict : DistrictClash (diagram M0) T p t := by
    by_cases first : Check1 P T β p t
    · exact retained_prefix_clash hP order ord whole (k := k) (fun h => failed ⟨first,h⟩)
    · exact retained_circle_clash hP order ord first
  obtain ⟨alphabet,names,g,bi,member,m,m',roots,roots',eq,lt⟩ := counterpair_of_clash conflict
  exact lt.ne (hid alphabet names g g bi bi member member m m' ⟨roots.choose⟩ ⟨roots'.choose⟩ eq)

#print axioms retained_order_necessity

end Mec.CtfMec.FactorId.Conflicts
