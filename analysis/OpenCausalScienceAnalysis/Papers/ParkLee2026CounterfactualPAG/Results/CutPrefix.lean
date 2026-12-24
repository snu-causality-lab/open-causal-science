import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Conflicts
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutGeometry

/-!
# Failure of the prefix assignment test after a successful CUT reduction

The counterpair separates the full conjunction of terms, including
the original free responses. No choice of one summand is assumed to
separate the probability of the entire event.
-/
noncomputable section

namespace CtfLean.CutPrefix

open Mec Mec.PMGVis Mec.CtfMec Mec.CtfMec.FactorId Mec.CtfMec.CutSuccess LabLean.Bridge.MecCtf
open Mec.CtfMec.FactorId.Assignment Mec.CtfMec.FactorId.Conflicts
open BowDownward LatentProjection AridInducingPaths LEGMarkSelection
open PAGRootedCompletion PAGSemanticCircleBuckets PAGUnnestedRetainedDiagram
open PAGUnnestedPrefixContexts PAGActualBucketSimplicial PAGParallelSelectedPcSource
open PAGBucketReachability PAGStandardAugmentation PAGParallelOrientedRows
open PAGParallelActiveRoutes PAGOrdinaryBoundaryRemoval PAGUnnestedConflictPath
open PAGUnnestedSelectedPcSources PAGParallelPcConflict PAGParallelPcActualPath
open PAGParallelAncestry PAGParallelBucketPcPaths PAGParallelPrefixPc
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource WorldTerms Congruence
open NormalizedComponentAtoms CanonicalTermDAG TermDAGEvaluation
open RationalFailureCounterpairs FullPrimitiveWorldSemantics
open CutTerms (parents parent_mem Witness normal atoms row_input agrees Matches)
open PAGRootedBucketOrientation PAGBucketElimination LoyalMAGCompletion
open scoped Classical
open private CircleAdj from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private Needs covered retained_path rows_of_failure from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Conflicts
open private balanced enumerated from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Assignment
open private transfer_selected_path from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcActualPath

variable {n : ℕ} {I B : Type} {X : Fin n → Type}
  {P : PMG n} {M0 : ADMG n} {β : Fin n → ℕ}
  {q : Query I B X} {s : Plan q} {g : WorldTerms.Graph (Fin n)}
  {ref : Diagram (Fin n)} {bi : Fin n → Fin n → Prop}

/-- Each variable has its own type, hence its own free symbol. -/
def output (q : Query I B X) (w : Fin n) : Option (X w) :=
  if Given q w then some (q.want w) else none

def labels (s : Plan q) (x w : Fin n) : Option (X w) :=
  (prescribed s x w).orElse (fun _ => output q w)

def Buckets (q : Query I B X) (ref : Diagram (Fin n)) : Prop :=
  ∀ x y, q.bucket x = q.bucket y ↔ bucketOf ref x = bucketOf ref y

def OccursAt (q : Query I B X) (s : Plan q) (g : WorldTerms.Graph (Fin n)) (x : Fin n) :=
  ∃ i, Live q s (parents g) i ∧ q.owner i = x

/-- The chosen representative is live. A source in the chosen bucket
reaches it along internal arrows, each of which carries a supplied term. -/
theorem source_occurs (parts : Buckets q ref) (ok : Success q s (parents g))
    {sources : Fin n → Prop}
    (orientation : BucketOrientation q.bucket (possibleParent ref) g.parent sources)
    {a : Fin n} (source : sources a) (chosen : Chosen q a) :
    OccursAt q s g a := by
  obtain ⟨r,picked⟩ := chosen
  have same : bucketOf ref a = bucketOf ref (q.owner r) :=
    (parts _ _).mp (ok.owner_pick _ _ picked).symm
  let inside := fun x => bucketOf ref a = bucketOf ref x
  have route : Walk (CircleAdj ref) a (q.owner r) := Quotient.exact same
  have lift {b : Fin n} (walk : Walk (CircleAdj ref) a b) :
      ReachWithin (possibleParent ref) inside a b := by
    induction walk with
    | refl => exact .refl rfl
    | @tail x y prev edge ih =>
      have joined : bucketOf ref a = bucketOf ref y := Quotient.sound (Walk.tail prev edge)
      exact ih.tail ⟨edge.1,edge.2.2⟩ joined
  have back {b : Fin n} (path : Walk (fun x y => g.parent x y ∧ inside y) a b) :
      inside b ∧ (OccursAt q s g b → OccursAt q s g a) := by
    induction path with
    | refl => exact ⟨rfl,id⟩
    | @tail x y _ edge ih =>
      refine ⟨edge.2,fun seen => ih.2 ?_⟩
      obtain ⟨j,live,rfl⟩ := seen
      have par := (parent_mem g).mpr edge.1
      have internal := (parts _ _).mpr (ih.1.symm.trans edge.2)
      have free := ok.inside j live x par internal
      cases h : s j x with
      | inl a => simp [h,kind] at free
      | inr i => exact ⟨i.val,.supply i live par h,i.property⟩
  exact (back (selected_reachability orientation source (lift route)).2).2
    ⟨r,ok.live_pick _ _ picked,rfl⟩

private theorem requested_eq (s : Plan q) (x w : Fin n) :
    requested (labels s) (output q) w x = labels s x w := by
  by_cases same : x = w
  · subst x
    simp [requested,labels,prescribed]
  · simp [requested,same]

private theorem labels_same (s : Plan q) {x y : Fin n} (same : q.bucket x = q.bucket y) (w : Fin n) :
    labels s x w = labels s y w := by
  simp only [labels,prescribed,same]

private theorem decode (s : Plan q) {f : Values X} (ok : Matches q f) (x w : Fin n) :
    (labels s x w).getD (f w) = row s f x w := by
  cases h : prescribed s x w with
  | some a => simp [labels,h,row]
  | none =>
    by_cases given : Given q w
    · simp [labels,h,row,output,given,ok w given]
    · simp [labels,h,row,output,given]

private theorem separates [∀ x, Nontrivial (X x)] {w : Fin n} {a b : Fin n}
    (ne : labels s a w ≠ labels s b w) :
    ∃ f, Matches q f ∧ row s f a w ≠ row s f b w := by
  have compare {f : Values X} (ok : Matches q f)
      (different : (labels s a w).getD (f w) ≠ (labels s b w).getD (f w)) :
      ∃ f, Matches q f ∧ row s f a w ≠ row s f b w :=
    ⟨f,ok,by simpa only [decode s ok] using different⟩
  by_cases given : Given q w
  · have fixed (x : Fin n) : labels s x w = some (row s q.want x w) := by
      cases h : prescribed s x w <;> simp [labels,row,h,output,given]
    exact ⟨q.want,fun _ _ => rfl,fun same => ne
      ((fixed a).trans ((congrArg some same).trans (fixed b).symm))⟩
  have avoid (x : X w) : ∃ f, Matches q f ∧ f w ≠ x := by
    obtain ⟨y,diff⟩ := exists_ne x
    refine ⟨Function.update q.want w y,?_,by simpa using diff⟩
    intro v hv
    exact Function.update_of_ne (show v ≠ w from fun e => given (e ▸ hv)) _ _
  cases left : labels s a w <;> cases right : labels s b w
  · exact (ne (left.trans right.symm)).elim
  · rename_i y
    obtain ⟨f,ok,apart⟩ := avoid y
    exact compare ok (by simpa [left,right] using apart)
  · rename_i x
    obtain ⟨f,ok,apart⟩ := avoid x
    exact compare ok (by simpa [left,right] using apart.symm)
  · exact compare (f := q.want) (fun _ _ => rfl) (by simpa [left,right] using ne)

variable [Fintype I]

private theorem value_in_block (ok : Success q s (parents g)) {f : Values X}
    (good : Matches q f) {x w : Fin n} (active : OccursAt q s g x)
    (read : x = w ∨ g.parent w x)
    (unique : OneNodePerVariable (normal q s g))
    {block : Fin n → Prop}
    (guarded : SymbolicallyConsistent (canonical (normal q s g)) block) (member : block x) :
    fullRow (canonical (normal q s g)) block (fun v _ => f v) f w = row s f x w := by
  obtain ⟨i,live,rfl⟩ := active
  rcases read with rfl | edge
  · have node : HasNode (normal q s g) (q.owner i) := ⟨_,CutTerms.retained s g live⟩
    rw [fullRow_output _ block guarded _ (agrees s g good) f _ node member]
    simp [row,prescribed]
  · rw [row_input s g good live edge unique guarded member]
    unfold CutTerms.input row
    rw [ok.kind_eq live (ok.live_chosen live) ((parent_mem g).mpr edge)]

variable [∀ v, Fintype (X v)] [∀ v, Nontrivial (X v)]

/-- A disagreement in a live district obstructs identification of the
whole conjunction. The proof assigns a free coordinate only to disprove
symbolic consistency of the normalized term DAG in that district. -/
theorem live_clash (ok : Success q s (parents g)) (member : DiagramInClass ref g bi)
    {active : Fin n → Prop} (seen : ∀ x, active x → OccursAt q s g x)
    {a b w : Fin n} (ha : active a) (hb : active b)
    (ra : a = w ∨ g.parent w a) (rb : b = w ∨ g.parent w b)
    (diff : labels s a w ≠ labels s b w)
    (route : Walk (biEdge (ambient g bi) active) a b) :
    Witness ref q s := by
  obtain ⟨f,good,apart⟩ := separates diff
  let A := normal q s g
  have node (x : Fin n) (hx : active x) : HasNode A x := by
    obtain ⟨i,live,rfl⟩ := seen x hx
    exact ⟨_,CutTerms.retained s g live⟩
  let block := fun x => HasNode A x ∧ Walk (biEdge (ambient g bi) (HasNode A)) a x
  have district : District (ambient g bi) (HasNode A) block := ⟨a,node a ha,fun _ => Iff.rfl⟩
  have first : block a := ⟨node a ha,.refl _⟩
  have second : block b := ⟨node b hb,route.lift (fun {_ _} e => ⟨node _ e.1,node _ e.2.1,e.2.2⟩)⟩
  refine ⟨g,bi,member,rejected_structural_query_has_rational_counterpair observationMenu bi
    member.choose_spec.2.2.symmetric _ ?_⟩
  rintro (bad | ⟨_,unique,guards,_⟩)
  · exact CutTerms.consistent s g bad
  · exact apart ((value_in_block ok good (seen _ ha) ra unique (guards block district) first).symm.trans
      (value_in_block ok good (seen _ hb) rb unique (guards block district) second))

private theorem conflict_on_path (hP : IsPAG P M0)
    (F : CutGeometry.Frame (diagram M0) q.bucket)
    (passes : ∀ d, Success q s (F.H d)) {w x y : Fin n}
    (apart : bucketOf (diagram M0) x ≠ bucketOf (diagram M0) y)
    (rx : Needs (diagram M0) w x) (ry : Needs (diagram M0) w y)
    (diff : labels s x w ≠ labels s y w)
    {scope : Finset (Fin n)} (subset : scope ⊆ retained q)
    (pc : PCRel P scope x y) : Witness (diagram M0) q s := by
  let _ : ∀ v, Inhabited (X v) := fun v => ⟨q.want v⟩
  obtain ⟨middle,path,inside,one⟩ := lemma75 hP apart pc
  let sources := fun z => z ∈ pathVertices x y middle
  have distinct : OneSourcePerBucket q.bucket sources :=
    fun a b ha hb same => one a b ha hb ((F.buckets a b).mp same)
  obtain ⟨d⟩ := rooted_elimination_exists_from_simplicial_vertices F.simplicial distinct
  let order : F.Order :=
    ⟨d.position,d.width,d.bounded,d.strictWithin,fun _ _ impossible => impossible.elim,
      d.laterNeighborsAdjacent⟩
  let graph := F.graph order
  have ok : Success q s (parents graph) := passes order
  have orientation : BucketOrientation q.bucket (possibleParent (diagram M0)) graph.parent sources :=
    F.oriented d
  have seen (z : Fin n) (hz : sources z) : OccursAt q s graph z :=
    source_occurs F.buckets ok orientation hz ((mem_retained q z).mp (subset (inside z hz)))
  obtain ⟨circles,valid,equiv,arrows⟩ := F.standard order
  let mag := completeWith (diagram M0) circles
  have parentsEq : graph.parent = mag.directed :=
    funext fun u => funext fun v => propext (arrows u v)
  have oriented : BucketOrientation q.bucket (possibleParent (diagram M0)) mag.directed sources :=
    parentsEq ▸ orientation
  have spouses := semantic_buckets_have_uniform_external_spouses F.valid (enumerated n) F.balance
  have actual : ActualPcPath mag sources x false y false middle :=
    transfer_selected_path (selected := sources) path
      (fun _ _ _ _ l r e => selected_pc_incidence F.valid F.marks
        (fun u v z out same => spouses u v z (fun h => out ((F.buckets _ _).mpr h))
          ((F.buckets _ _).mp same)) valid equiv oriented l r e)
      (fun _ selected _ => selected) (fun _ picked => picked)
  have reads {z : Fin n} (need : Needs (diagram M0) w z) : ReadsCoordinate mag w z := by
    rcases need with equal | ⟨edge,outside⟩
    · exact .inl equal
    · exact .inr (oriented.outside w z z (fun e => outside ((F.buckets _ _).mp e)) rfl edge)
  have start : sources x := List.mem_cons_self
  have stop : sources y := by simp [sources,pathVertices]
  obtain ⟨a,b,real,compatible,same,ra,rb,ha,hb,unequal,route⟩ :=
    actual_conflicting_pc_path_has_one_compatible_district valid sources (fun z => labels s z w)
      start stop (reads rx) (reads ry) diff actual
  have shape : (⟨graph.parent,real.bidirected⟩ : Diagram (Fin n)) = real := by
    rw [parentsEq,← same]
  have member : DiagramInClass (diagram M0) graph real.bidirected :=
    ⟨mag,valid,MarkovEquivalent.symm equiv,shape.symm ▸ compatible⟩
  have used {z : Fin n} (h : ReadsCoordinate mag w z) : z = w ∨ graph.parent w z :=
    h.elim Or.inl (fun e => .inr (parentsEq.symm ▸ e))
  exact live_clash ok member seen ha hb (used ra) (used rb) unequal route

omit [Fintype I] [∀ v, Fintype (X v)] [∀ v, Nontrivial (X v)] in
/-- A CUT row reads its own bucket only through shared response labels. -/
theorem circle_automatic (P : PMG n) (s : Plan q)
    (F : CutGeometry.Frame ref q.bucket)
    (ord : RetainedOrder ref (retained q) β) :
    Check1 P (retained q) β (labels s) (output q) := by
  intro x hx y hy eq _
  have same := (F.buckets y x).mpr ((ord.buckets y x hy hx).mpr eq)
  simp [labels,prescribed,same]

/-- The original term conjunction has a positive rational counterpair
if the test fails symbolically after CUT has succeeded. -/
theorem failed_prefix_witness (hP : IsPAG P M0) (F : CutGeometry.Frame (diagram M0) q.bucket)
    (ord : RetainedOrder (diagram M0) (retained q) β)
    (passes : ∀ d, Success q s (F.H d)) {k : ℕ}
    (failed : ¬ ∃ v, Check2 P (retained q) β (labels s) (output q) v k) :
    Witness (diagram M0) q s := by
  let _ : ∀ v, Inhabited (X v) := fun v => ⟨q.want v⟩
  have whole : IsWhole (bucketOf (diagram M0)) (retained q) := by
    intro x y hx same
    obtain ⟨i,hi⟩ := (mem_retained q x).mp hx
    exact (mem_retained q y).mpr ⟨i, by rw [← (F.buckets x y).mpr same,hi]⟩
  obtain ⟨i,w,x,y,hx,hy,rx,ry,diff⟩ := rows_of_failure hP ord whole failed
  rw [requested_eq,requested_eq] at diff
  have apart : bucketOf (diagram M0) x ≠ bucketOf (diagram M0) y :=
    fun equal => diff (labels_same s ((F.buckets _ _).mpr equal) w)
  exact conflict_on_path hP F passes apart rx ry diff
    (Finset.filter_subset _ _) (retained_path hP ord hx hy apart)

#print axioms source_occurs
#print axioms live_clash
#print axioms circle_automatic
#print axioms failed_prefix_witness

end CtfLean.CutPrefix
