import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutMap
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.RealTables
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformEvidenceReduction

/-!
# The structural-zero branch over all finite interpretations

Names are distinct at each variable. A conflict in any fixed equality
closure is invariant under renaming and adding unused values. Necessity
tests a single extension with one fresh value per response position at
each variable. Sufficiency needs no spare values in the models compared.
-/

noncomputable section
namespace CtfLean.CutZero

open Mec Mec.CtfMec Mec.CtfMec.Merge Mec.CtfMec.Zero LabLean.Pmg
open CutPast UniformEvidenceReduction

variable {n m : ℕ} {X Y : Fin n → Type} {R : Past X m}
variable {P : PMG n} {M0 : ADMG n} {T : PMG n → Prop}
variable {A : Fin n → Finset (Fin n)} {h : ∀ t, X t → Y t}

def Identified (R : Past X m) (P : PMG n) (M0 : ADMG n) : Prop :=
  ∀ (a : NamedAlphabet X), NamesPreserved a →
    ∀ [∀ t, Inhabited (a.carrier t)] [∀ t, DecidableEq (a.carrier t)],
      RealTables.Identified (mapPast a.interpret R) P M0

def tagged (h : ∀ t, X t → Y t) (p : Σ t, X t) : Σ t, Y t := ⟨p.1, h p.1 p.2⟩

theorem tagged_inj (inj : ∀ t, Function.Injective (h t)) :
    Function.Injective (tagged h) := by
  rintro ⟨t, x⟩ ⟨s, y⟩ e
  have ts : t = s := congrArg Sigma.fst e
  subst s
  have xy : x = y := inj t (eq_of_heq (Sigma.mk.inj e).2)
  rw [xy]

theorem different_map (inj : ∀ t, Function.Injective (h t))
    (diff : SingleValue.DifferentRequired R) :
    SingleValue.DifferentRequired (mapPast h R) := by
  obtain ⟨i, j, x, y, lt, hv, hx, hy, ne⟩ := diff
  refine ⟨i, j, h _ x, h _ y, lt, hv, ?_, ?_, fun eq => ne (tagged_inj inj eq)⟩
  · simp [mapPast, hx]
  · simp [mapPast, hy]

theorem resp_map (h : ∀ t, X t → Y t) (R : Past X m) (i : Fin m) :
    (mapPast h R).resp i = mapSym h (R.resp i) := by
  simp only [Past.resp, mapPast]
  cases R.value i <;> rfl

theorem sym_inj (inj : ∀ t, Function.Injective (h t)) :
    Function.Injective (mapSym (m := m) h) := by
  intro a b eq
  cases a with
  | spec p =>
    cases b with
    | idx => cases eq
    | spec q =>
      have e : tagged h p = tagged h q := Sym.spec.inj eq
      exact congrArg Sym.spec (tagged_inj inj e)
  | idx i =>
    cases b with
    | spec => cases eq
    | idx j => exact congrArg Sym.idx (Sym.idx.inj eq)

theorem forced_map (h : ∀ t, X t → Y t) {s t : Sym X m}
    (f : Forced R A s t) :
    Forced (mapPast h R) A (mapSym h s) (mapSym h t) := by
  induction f with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jk => exact .trans ih jk
  | idx i =>
    rw [← resp_map]
    exact .idx i
  | step i j hv _ ih =>
    rw [← resp_map, ← resp_map]
    exact .step i j hv ih

/-- Every nontrivial equality in the enlarged closure comes from an
original equality. Fresh literals can only be equal to themselves. -/
theorem forced_pull (inj : ∀ t, Function.Injective (h t)) {a b : Sym Y m}
    (f : Forced (mapPast h R) A a b) :
    a = b ∨ ∃ s t, mapSym h s = a ∧ mapSym h t = b ∧ Forced R A s t := by
  induction f with
  | refl => exact .inl rfl
  | symm _ ih =>
    rcases ih with e | ⟨s,t,hs,ht,fst⟩
    · exact .inl e.symm
    · exact .inr ⟨t,s,ht,hs,.symm fst⟩
  | trans _ _ ih jk =>
    rcases ih with e | ⟨s,t,hs,ht,fst⟩
    · rw [e]
      exact jk
    rcases jk with e | ⟨u,v,hu,hv,fuv⟩
    · exact .inr ⟨s,t,hs,ht.trans e,fst⟩
    · have tu := sym_inj inj (ht.trans hu.symm)
      subst u
      exact .inr ⟨s,v,hs,hv,.trans fst fuv⟩
  | idx i =>
    exact .inr ⟨.idx i,R.resp i,rfl,(resp_map h R i).symm,.idx i⟩
  | step i j hv _ ih =>
    refine .inr ⟨R.resp i,R.resp j,(resp_map h R i).symm,(resp_map h R j).symm,
      .step i j hv ?_⟩
    intro w hw
    rcases ih w hw with e | ⟨s,t,hs,ht,fst⟩
    · have eq : R.par i w = R.par j w := sym_inj inj e
      rw [eq]
      exact .refl _
    · have si : s = R.par i w := sym_inj inj hs
      have tj : t = R.par j w := sym_inj inj ht
      subst s
      subst t
      exact fst

theorem conflict_map_iff (inj : ∀ t, Function.Injective (h t)) :
    ForcedConflict (mapPast h R) A ↔ ForcedConflict R A := by
  constructor
  · rintro ⟨p,q,ne,f⟩
    rcases forced_pull inj f with e | ⟨s,t,hs,ht,fst⟩
    · exact (ne (Sym.spec.inj e)).elim
    cases s with
    | idx => cases hs
    | spec x =>
      cases t with
      | idx => cases ht
      | spec y =>
        refine ⟨x,y,?_,fst⟩
        rintro rfl
        exact ne (Sym.spec.inj (hs.symm.trans ht))
  · rintro ⟨p,q,ne,f⟩
    exact ⟨tagged h p, tagged h q, fun e => ne (tagged_inj inj e), forced_map h f⟩

/-- All MAGs rejecting forces zero in an arbitrary interpretation.
The actual diagram's directed arrows persist in its induced MAG. -/
theorem zero_of_mags (hP : IsPAG P M0)
    (reject : ∀ M, MEC M0 M → ForcedConflict R (diagPa M))
    (a : NamedAlphabet X) (inj : NamesPreserved a)
    [∀ t, Inhabited (a.carrier t)] [∀ t, DecidableEq (a.carrier t)]
    {L : Type} {U : L → Type} [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
    (S : SCM n a.carrier L U) (hc : S.toMech.CompatPAG M0) :
    pastSum (mapPast a.interpret R) P S = 0 := by
  by_contra hne
  obtain ⟨σ, u, adm, holds⟩ := exists_of_pastSum_ne_zero hne
  have cons := consistent_of_holds hP S.toMech hc holds
  have conf := (conflict_map_iff (h := a.interpret) inj).mpr (reject S.toMech.diag.mag hc)
  refine not_conflict_of_consistent adm (cons.mono ?_) conf
  intro w t ht
  simp only [diagPa, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ADMG.mag_dir_of_dir S.toMech.diag_wf ht

/-- Enlarging each variable by exactly m values suffices, even if the
input has no literal of a particular variable. -/
def enlarged (X : Fin n → Type) [∀ t, Fintype (X t)] (i : Fin m) : NamedAlphabet X :=
  ⟨fun t => X t ⊕ Fin m,fun _ => inferInstance,fun _ => .inr i,fun _ => .inl⟩

def fresh (X : Fin n → Type) (t : Fin n) (k : Fin m) : X t ⊕ Fin m := .inr k

theorem fresh_inj (X : Fin n → Type) (t : Fin n) : Function.Injective (fresh (m := m) X t) :=
  fun _ _ e => Sum.inr.inj e

theorem fresh_new (R : Past X m) (w : Fin n) (l : Fin m) :
    ¬ Mentions (mapPast (Y := fun t => X t ⊕ Fin m) (fun _ => Sum.inl) R)
      ⟨w, fresh X w l⟩ := by
  have ne : ∀ s : Sym X m, mapSym (Y := fun t => X t ⊕ Fin m) (fun _ => Sum.inl) s ≠
      .spec ⟨w, fresh X w l⟩ := by
    intro s eq
    cases s with
    | idx => cases eq
    | spec p =>
      let isOld : (Σ t, X t ⊕ Fin m) → Bool := fun z => Sum.elim (fun _ => true) (fun _ => false) z.2
      have bad : true = false := congrArg isOld (Sym.spec.inj eq)
      cases bad
  rintro (⟨k, eq⟩ | ⟨i, t, eq⟩)
  · rw [resp_map] at eq
    exact ne _ eq
  · exact ne (R.par i t) eq

variable [∀ t, Fintype (X t)]

theorem enlarged_inj (X : Fin n → Type) [∀ t, Fintype (X t)] (i : Fin m) :
    NamesPreserved (enlarged X i) := fun _ _ _ e => Sum.inl.inj e

theorem mags_iff_enlarged (hP : IsPAG P M0) (wf : R.WellFormed)
    (i : Fin m) [∀ t, Inhabited ((enlarged X i).carrier t)]
    [∀ t, DecidableEq ((enlarged X i).carrier t)] :
    (∀ M, MEC M0 M → ForcedConflict R (diagPa M)) ↔
      ∀ (L : Type) (U : L → Type) [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
        (S : SCM n (enlarged X i).carrier L U), S.toMech.CompatPAG M0 →
          pastSum (mapPast (enlarged X i).interpret R) P S = 0 := by
  have hw := (wellFormed_map (enlarged X i).interpret R).mpr wf
  rw [← prop1_mags hw hP (fresh X) (fresh_inj X) (fresh_new R)]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    (conflict_map_iff (h := (enlarged X i).interpret) (enlarged_inj X i)).symm

/-- In the distinct-requirement branch, uniform identification is
equivalent to a conflict for every MAG of the equivalence class. -/
theorem identified_iff_mags (hP : IsPAG P M0) (wf : R.WellFormed)
    (diff : SingleValue.DifferentRequired R) :
    Identified R P M0 ↔ ∀ M, MEC M0 M → ForcedConflict R (diagPa M) := by
  constructor
  · intro hid
    classical
    let i := Classical.choose diff
    let a := enlarged X i
    let _ : ∀ t, Inhabited (a.carrier t) := fun t => ⟨a.reference t⟩
    have hd := different_map (h := a.interpret) (enlarged_inj X i) diff
    exact (mags_iff_enlarged hP wf i).mpr
      ((RealTables.identified_iff_zero hP hd).mp (hid a (enlarged_inj X i)))
  · intro reject a inj _ _
    apply (RealTables.identified_iff_zero hP (different_map (h := a.interpret) inj diff)).mpr
    intro L U _ _ _ S hc
    exact zero_of_mags hP reject a inj S hc

/-- A search is used only through terminality at repeated variables,
coverage and completion of arrows. No local transformation rule is assumed
to have those properties without a separate proof. -/
theorem identified_iff_search (hP : IsPAG P M0) (wf : R.WellFormed)
    (diff : SingleValue.DifferentRequired R) (search : Search R M0 T) :
    Identified R P M0 ↔ ∀ Q, T Q → ForcedConflict R (possPa Q) := by
  classical
  let i := Classical.choose diff
  let a := enlarged X i
  let _ : ∀ t, Inhabited (a.carrier t) := fun t => ⟨a.reference t⟩
  have hw := (wellFormed_map a.interpret R).mpr wf
  have mapped : Search (mapPast a.interpret R) M0 T :=
    ⟨search.terminal, search.cover, search.complete⟩
  rw [identified_iff_mags hP wf diff, mags_iff_enlarged hP wf i,
    ← prop1 hw mapped (fresh X) (fresh_inj X) (fresh_new R) hP]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    conflict_map_iff (h := a.interpret) (enlarged_inj X i)

#print axioms different_map
#print axioms forced_map
#print axioms forced_pull
#print axioms conflict_map_iff
#print axioms zero_of_mags
#print axioms fresh_new
#print axioms mags_iff_enlarged
#print axioms identified_iff_mags
#print axioms identified_iff_search

end CtfLean.CutZero
