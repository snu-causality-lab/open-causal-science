import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DistrictRecovery
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSinks

/-! A district reached by valid graphical fixing has a kernel-recovery path.
Restriction and sink summation are the only nontrivial operations in the path. -/

namespace CtfLean.IntrinsicKernelPath

open WorldTerms FiniteExogenous DistrictRecovery
open IntrinsicSinks (FixSeq District Intrinsic)

variable {Var : Type} {graph : WorldTerms.Graph Var} {bidirected : Var → Var → Prop}

def ambient (graph : WorldTerms.Graph Var) (bidirected : Var → Var → Prop) :
    IntrinsicSinks.Graph Var := ⟨graph.parent, bidirected⟩

def Recoverable (graph : WorldTerms.Graph Var) (bidirected : Var → Var → Prop)
    (source : List Var) (retained : Var → Prop) : Prop :=
  ∃ nodes, (fun x => x ∈ nodes) = retained ∧ KernelPath graph bidirected source nodes

private theorem district_subset {G : IntrinsicSinks.Graph Var} {R D : Var → Prop}
    (district : District G R D) : ∀ x, D x → R x := by
  obtain ⟨_, _, members⟩ := district
  exact fun x h => ((members x).mp h).1

private theorem district_nonadjacent_within {R D C : Var → Prop}
    (district : District (ambient graph bidirected) R D)
    (within : ∀ x, C x → R x) : Nonadjacent bidirected D (fun x => C x ∧ ¬ D x) := by
  constructor
  · rintro x hd ⟨_, notD⟩
    exact notD hd
  · rintro x y hd ⟨hy, notD⟩
    have xr := district_subset district x hd
    have yr := within y hy
    have contradiction (edge : bidirected y x ∨ bidirected x y) : False := by
      have walk : IntrinsicSinks.Walk (IntrinsicSinks.biEdge (ambient graph bidirected) R) y x :=
        .tail (.refl y) ⟨yr, xr, edge⟩
      exact IntrinsicSinks.outside_stays_outside district (by intro _ h; exact h) yr notD walk hd
    exact ⟨fun edge => contradiction (Or.inr edge), fun edge => contradiction (Or.inl edge)⟩

private theorem restrict_recoverable (variables : Enumerated Var) {source : List Var}
    {retained chosen : Var → Prop}
    (recoverable : Recoverable graph bidirected source retained)
    (included : ∀ x, chosen x → retained x)
    (separated : Nonadjacent bidirected chosen (fun x => retained x ∧ ¬ chosen x)) :
    Recoverable graph bidirected source chosen := by
  obtain ⟨current, hCurrent, hPath⟩ := recoverable
  obtain ⟨ordered, hOrder, hOrdered⟩ := exists_sinkOrder (graph := graph) variables retained
  obtain ⟨target, _, hTarget⟩ := exists_sinkOrder (graph := graph) variables chosen
  refine ⟨target, funext (fun x => propext (hTarget x)), hPath.append ?_⟩
  have reorder : KernelMove graph bidirected current ordered :=
    .reorder (fun x => (Iff.of_eq (congrFun hCurrent x)).trans (hOrdered x).symm)
  have restrict : KernelMove graph bidirected ordered target := .district hOrder
    (fun x hx => (hOrdered x).mpr (included x ((hTarget x).mp hx))) (by
      have orderedEq : (fun x => x ∈ ordered) = retained := funext fun x => propext (hOrdered x)
      have targetEq : (fun x => x ∈ target) = chosen := funext fun x => propext (hTarget x)
      change Nonadjacent bidirected (fun x => x ∈ target)
        (fun x => (fun y => y ∈ ordered) x ∧ ¬ (fun y => y ∈ target) x)
      rw [orderedEq, targetEq]
      exact separated)
  exact .step reorder (.step restrict (.refl target))

private theorem erase_recoverable (variables : Enumerated Var) {source : List Var}
    {retained : Var → Prop} (fixed : Var)
    (recoverable : Recoverable graph bidirected source retained)
    (whenPresent : retained fixed → IntrinsicSinks.Sink (ambient graph bidirected) retained fixed) :
    Recoverable graph bidirected source (IntrinsicSinks.erase retained fixed) := by
  classical
  obtain ⟨current, currentEq, path⟩ := recoverable
  by_cases present : retained fixed
  · obtain ⟨tail, _, tailMembers⟩ :=
      exists_sinkOrder (graph := graph) variables (IntrinsicSinks.erase retained fixed)
    have tailEq : (fun x => x ∈ tail) = IntrinsicSinks.erase retained fixed :=
      funext (fun x => propext (tailMembers x))
    have notInTail : fixed ∉ tail := fun h => ((tailMembers fixed).mp h).2 rfl
    have headMembers : ∀ x, x ∈ fixed :: tail ↔ retained x := by
      intro x
      rw [List.mem_cons, tailMembers x]
      constructor
      · rintro (same | h)
        · simpa only [same] using present
        · exact h.1
      · intro h
        by_cases same : x = fixed
        · exact Or.inl same
        · exact Or.inr ⟨h, same⟩
    have reorder : KernelMove graph bidirected current (fixed :: tail) :=
      .reorder (fun x => (Iff.of_eq (congrFun currentEq x)).trans (headMembers x).symm)
    have eliminate : KernelMove graph bidirected (fixed :: tail) tail :=
      .sink notInTail ⟨List.mem_cons_self, fun x hx => whenPresent present x ((headMembers x).mp hx)⟩
    exact ⟨tail, tailEq, path.append (.step reorder (.step eliminate (.refl tail)))⟩
  · have same : IntrinsicSinks.erase retained fixed = retained := by
      funext x
      exact propext ⟨And.left, fun hx => ⟨hx, fun eq => present (eq ▸ hx)⟩⟩
    exact ⟨current, currentEq.trans same.symm, path⟩

private theorem recover_districts_after_fixing (variables : Enumerated Var) {source : List Var}
    {initial finalSet : Var → Prop} {fixed : List Var}
    (fixes : FixSeq (ambient graph bidirected) initial fixed finalSet)
    (initialDistricts : ∀ C, District (ambient graph bidirected) initial C →
      Recoverable graph bidirected source C) :
    ∀ D, District (ambient graph bidirected) finalSet D → Recoverable graph bidirected source D := by
  induction fixes with
  | nil => exact initialDistricts
  | @cons R x remaining rest fixable later ih =>
    apply ih
    intro D district
    obtain ⟨C, oldDistrict, included⟩ := IntrinsicSinks.district_after_fixing_subset_old x district
    have oldRecoverable := initialDistricts C oldDistrict
    have erased := erase_recoverable variables x oldRecoverable (fun inside =>
      IntrinsicSinks.fixable_is_sink_inside_district fixable oldDistrict inside graph.rank
        (by intro _ _ edge; exact graph.parentBefore edge))
    have inErased (v : Var) (hv : D v) : IntrinsicSinks.erase C x v :=
      ⟨included v hv, (district_subset district v hv).2⟩
    have spatialSubset (v : Var) (hv : IntrinsicSinks.erase C x v) : IntrinsicSinks.erase R x v :=
      ⟨district_subset oldDistrict v hv.1, hv.2⟩
    exact restrict_recoverable variables erased inErased (district_nonadjacent_within district spatialSubset)

/-- Every intrinsic block of an experiment has a path from its ordinary
input kernel, using the ambient arrows and exactly the fixed vertices. -/
theorem intrinsic_has_recovery_path (variables : Enumerated Var) {source : List Var}
    {retained : Var → Prop}
    (intrinsic : Intrinsic (ambient graph bidirected) (fun x => x ∈ source) retained) :
    Recoverable graph bidirected source retained := by
  obtain ⟨_, _, fixings, district⟩ := intrinsic
  have initial : Recoverable graph bidirected source (fun x => x ∈ source) :=
    ⟨source, rfl, .refl source⟩
  exact recover_districts_after_fixing variables fixings (fun _ h =>
    restrict_recoverable variables initial (district_subset h)
      (district_nonadjacent_within h (fun _ hx => hx))) _ district

#print axioms intrinsic_has_recovery_path

end CtfLean.IntrinsicKernelPath
