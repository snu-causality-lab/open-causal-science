import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutGeometry
/-! Non-identification for the two rejection branches of CUT-REDUCE. -/
noncomputable section
namespace CtfLean.CutGeometry
open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection CtfLean.CutTerms
open BowDownward LatentProjection PAGStandardAugmentation PAGRootedCompletion
open PAGVisibleColliderTransfer PAGParallelAncestry IntrinsicSinks
open scoped Classical

variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {s : Plan q} {R : Diagram (Fin n)} {F : Frame R q.bucket}
variable [Fintype I] [∀ v, Fintype (X v)] [∀ v, Nontrivial (X v)]

theorem first_witness (red : Reduced q s) (bad : First q s F.H (InvariantVisibility R)) :
    Witness R q s := by
  obtain ⟨d,i,p,live,edge,hidden,a,hard⟩ := bad
  have dir := (parent_mem (F.graph d)).mp edge
  obtain ⟨g,bi,belongs,bow,arrow,_,keep⟩ := F.augment d dir hidden
  exact fixed_bow red belongs (keep_live keep live ((F.graph d).parentBefore dir)) arrow bow hard

/-- If neither rejection has a witness, trace the parent label back through
every supplier on any internal path. At each edge a label change would give
a compatible bow without losing the path to a query. -/
theorem trace_label (red : Reduced q s) (no : ¬ Witness R q s)
    (d : F.Order) {p x : Fin n} {i : I} (li : Live q s (F.H d) i)
    (ext : q.bucket p ≠ q.bucket (q.owner i)) (parent : p ∈ F.H d (q.owner i))
    (route : ReachWithin (F.graph d).parent (fun z => q.bucket z = q.bucket (q.owner i)) x (q.owner i)) :
    ∃ j, Live q s (F.H d) j ∧ q.owner j = x ∧ kind (s j p) = kind (s i p) := by
  let b := q.bucket (q.owner i)
  have common {z} (h : q.bucket z = b) : (F.graph d).parent p z :=
    ⟨F.uniform ext h.symm ((parent_mem _).mp parent).1, .inl (fun e => ext (e.trans h))⟩
  have climb {z} (path : Walk (fun u v => (F.graph d).parent u v ∧ q.bucket v = b) x z) :
      q.bucket z = b → ∀ k, q.owner k = z → Live q s (F.H d) k →
      ∃ j, Live q s (F.H d) j ∧ q.owner j = x ∧ kind (s j p) = kind (s k p) := by
    induction path with
    | refl => exact fun _ k hk lk => ⟨k,lk,hk,rfl⟩
    | @tail u v path pair ih =>
      intro hv k eq lk
      subst v
      have hu : q.bucket u = b := by
        cases path with
        | refl => exact route.1
        | tail _ prev => exact prev.2
      have same := hu.trans hv.symm
      have hidden := internal_possible_parent_is_invisible F.marks u _ same pair.1.1
      obtain ⟨g,bi,belongs,bow,arrow,outside,keep⟩ := F.augment d pair.1 hidden
      have live := keep_live keep lk ((F.graph d).parentBefore pair.1)
      cases value : s k u with
      | inl a => exact (no (fixed_bow red belongs live arrow bow value)).elim
      | inr j =>
        have orig := Live.supply j lk ((parent_mem _).mpr pair.1) value
        have newLive := Live.supply j live ((parent_mem _).mpr arrow) value
        have agree : kind (s j.val p) = kind (s k p) := by
          by_contra ne
          apply no
          have left : g.parent p (q.owner j.val) := by
            rw [j.property]
            exact outside _ _ (fun e => ext (e.trans hu)) (common hu)
          have right := outside _ _ (fun e => ext (e.trans hv)) (common hv)
          exact clash red belongs newLive live left right (.inr (by rw [j.property]; exact bow)) ne
        obtain ⟨t,lt,ht,eq⟩ := ih hu j.val j.property orig
        exact ⟨t,lt,ht,eq.trans agree⟩
  exact climb route.2 rfl i rfl li

theorem second_witness (red : Reduced q s) (bad : Second q s F.H) :
    Witness R q s := by
  obtain ⟨d,i,j,p,li,lj,same,ext,pi,pj,ne⟩ := bad
  by_contra no
  obtain ⟨x,hx,route⟩ := F.source d (q.owner i)
  obtain ⟨u,lu,hu,eu⟩ := trace_label red no d li ext pi (route _ rfl)
  have rj := route _ same.symm
  have extj : q.bucket p ≠ q.bucket (q.owner j) := fun h => ext (h.trans same.symm)
  have alt : ReachWithin (F.graph d).parent (fun z => q.bucket z = q.bucket (q.owner j)) x
      (q.owner j) := by rw [← same]; exact rj
  obtain ⟨v,lv,hv,ev⟩ := trace_label red no d lj extj pj alt
  obtain ⟨bi,belongs⟩ := F.member d
  have e : (F.graph d).parent p x :=
    ⟨F.uniform ext hx.symm ((parent_mem _).mp pi).1,.inl (fun h => ext (h.trans hx))⟩
  exact no (clash red belongs lu lv (hu.symm ▸ e) (hv.symm ▸ e) (.inl (hu.trans hv.symm))
    (fun eq => ne (eu.symm.trans (eq.trans ev))))

theorem rejection (red : Reduced q s) (init : Setup q s F.H (InvariantVisibility R))
    (bad : Failed q s F.H (InvariantVisibility R)) : Witness R q s :=
  (init.failed_iff.mp bad).elim (first_witness (F := F) red) (second_witness (F := F) red)

theorem dichotomy (red : Reduced q s) (init : Setup q s F.H (InvariantVisibility R)) :
    (Failed q s F.H (InvariantVisibility R) ∧ Witness R q s) ∨
    (¬ Failed q s F.H (InvariantVisibility R) ∧ ∀ d, Success q s (F.H d)) := by
  by_cases failed : Failed q s F.H (InvariantVisibility R)
  · exact .inl ⟨failed,rejection red init failed⟩
  · exact .inr ⟨failed,init.success failed⟩

#print axioms first_witness
#print axioms trace_label
#print axioms second_witness
#print axioms rejection
#print axioms dichotomy
end CtfLean.CutGeometry
