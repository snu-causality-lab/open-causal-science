import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.ModelBridge

/-!
# The finite independent-root model classes in both directions

Every positive Mec.SCM gives an explicit clique-root presentation.
Together with ModelBridge this identifies the two model comparisons
for a fixed factor, and also for identification of the ordinary table.
-/

namespace Mec.CtfMec.FactorId.ModelBridge

open Mec LabLean.Bridge.MecCtf
open CtfLean CtfLean.WorldTerms CtfLean.KernelSemantics CtfLean.KernelFactorization
open CtfLean.FiniteProductLaw CtfLean.RealWeights CtfLean.UniformEvidenceReduction
open CtfLean.PAGStandardAugmentation CtfLean.PAGOrdinarySuccessAgreement
open CtfLean.Ordinary CtfLean.PAGUnnestedPrefixContexts
open Mec.CtfMec.FactorId.Assignment

variable {n : ℕ} {P : PMG n} {M0 : ADMG n} {X : Fin n → Type}

namespace Packed

def graph (A : Packed X) : WorldTerms.Graph (Fin n) where
  parent := (diagram A.scm.toMech.diag).directed
  rank := A.scm.toMech.rank
  parentBefore h := A.scm.toMech.pa_rank (A.scm.toMech.diag_dir.mp h)

abbrev bid (A : Packed X) := (diagram A.scm.toMech.diag).bidirected

theorem member (A : Packed X) (hP : IsPAG P M0) (compat : A.scm.toMech.CompatPAG M0) :
    DiagramInClass (diagram M0) A.graph A.bid := by
  obtain ⟨valid, equivalent⟩ := candidate_of_mec hP.1 compat
  exact ⟨_, valid, LEGMarkSelection.MarkovEquivalent.symm equivalent,
    compatibleWith_mag A.scm.toMech.diag_wf⟩

def scope (A : Packed X) (l : A.L) (i : Fin n) := l ∈ A.scm.toMech.ex i

theorem clique (A : Packed X) (l : A.L) (i j : Fin n)
    (ne : i ≠ j) (hi : A.scope l i) (hj : A.scope l j) : A.bid i j := by
  change A.scm.toMech.diag.bi i j = true
  simp only [Mech.diag, decide_eq_true_eq]
  exact ⟨ne, l, Finset.mem_inter.mpr ⟨hi, hj⟩⟩

private theorem root_exists (A : Packed X) (l : A.L) : Nonempty (A.U l) := by
  by_contra empty
  have zero : ∑ a, A.scm.p l a = 0 :=
    Finset.sum_eq_zero (fun a _ => (empty ⟨a⟩).elim)
  exact zero_ne_one (zero.symm.trans (A.scm.p_sum l))

variable [∀ i, Inhabited (X i)]

/-- Extend the two local inputs arbitrarily on coordinates the equation
cannot read. Root values exist by normalization, even with zero masses. -/
noncomputable def response (A : Packed X) (i : Fin n)
    (u : (l : Subtype (fun l => A.scope l i)) → A.U l.val) :
    FiniteExogenous.ResponseTable X A.graph i := by
  classical
  exact fun v => A.scm.toMech.f i
    (fun j => if h : A.graph.parent j i then v j h else default)
    (fun l => if h : A.scope l i then u ⟨l,h⟩ else Classical.choice (A.root_exists l))

noncomputable def mech (A : Packed X) : FiniteExogenous.LocalModel X (∀ l, A.U l) A.graph :=
  ScopedRoots.localModel A.scope A.response

theorem reads (A : Packed X) (i : Fin n) (u : ∀ l, A.U l) (v : Valuation X) :
    A.mech.toModel.mechanism i u (fun j _ => v j) = A.scm.toMech.f i v u := by
  classical
  unfold mech
  change A.response i (fun l => u l.val) (fun j _ => v j) = _
  unfold response
  refine Eq.trans (A.scm.toMech.f_pa i _ v _ ?_) (A.scm.toMech.f_ex i v _ u ?_)
  · intro j hj
    exact dite_eq_left (show A.graph.parent j i from A.scm.toMech.diag_dir.mpr hj)
  · intro l hl
    exact dite_eq_left (show A.scope l i from hl)

noncomputable def distribution (A : Packed X) :=
  ofProduct A.scm.p A.scm.p_nonneg A.scm.p_sum

theorem fixed (A : Packed X) (p : Fin n → Valuation X) (t : Valuation X) (T : Finset (Fin n)) :
    fixP A.scm p t T =
      mass A.distribution (fun u => ∀ i ∈ T, A.mech.toModel.mechanism i u (fun j _ => p i j) = t i) := by
  rw [distribution, ofProduct_mass]
  simp only [reads] ; rfl

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem kernel (A : Packed X) (T : Finset (Fin n)) :
    A.scm.Q T = kernelMass A.mech.toModel A.distribution (· ∈ T) := by
  classical
  funext v
  rw [Q_eq_fixP, fixed]
  unfold mass kernelMass
  refine @eventMass_eq_of_equivalence (∀ l, A.U l) ℝ _ _ _ _ A.distribution _ _
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
  intro state
  exact (@kernel_event_iff_parent_constraints (Fin n) X (∀ l, A.U l) A.graph A.mech.toModel
    state (· ∈ T) (fun _ => Classical.propDecidable _) v).symm

theorem observation (A : Packed X) :
    A.scm.Q Finset.univ = observedMass A.mech.toModel A.distribution :=
  (A.kernel _).trans (full_kernel_is_observation _ _)

noncomputable def model (A : Packed X) (pos : ∀ v, 0 < A.scm.Q Finset.univ v) :
    PositiveModel.{0,0} X A.graph A.bid where
  State := ∀ l, A.U l
  mechanism := A.mech
  law := A.distribution
  independent := by
    intro left right separated
    rw [distribution, ofProduct_mass]
    exact ScopedRoots.block_independent_of_clique_scoped_roots _ A.scope A.bid A.clique
      (product_independent_blocks A.scm.p A.scm.p_sum) A.response separated
  positive := by rw [← A.observation]; exact pos

noncomputable def presentation (A : Packed X) (pos : ∀ v, 0 < A.scm.Q Finset.univ v) :
    CliqueRootRecording.Presentation (A.model pos) where
  Root := A.L
  RootValue := A.U
  rootFinite := A.fL
  rootDecidableEq := A.dL
  rootValueFinite := A.fU
  scope := A.scope
  clique := A.clique
  weight := A.scm.p
  nonnegative := A.scm.p_nonneg
  normalized := A.scm.p_sum
  encode := Equiv.refl _
  localResponse := A.response
  reads _ _ := rfl
  mass_eq event := congrFun (ofProduct_mass A.scm.p A.scm.p_nonneg A.scm.p_sum) event

end Packed

variable {Name : Fin n → Type} {T : Finset (Fin n)} {p : Fin n → Valuation Name}
variable {t : Valuation Name}

/-- Identification quantified directly over positive finite Mec.SCMs. -/
def MecIdentified (P : PMG n) (M0 : ADMG n) (T : Finset (Fin n))
    (p : Fin n → Valuation Name) (t : Valuation Name) : Prop :=
  ∀ (a : NamedAlphabet Name), NamesPreserved a →
    ∀ [∀ i, Inhabited (a.carrier i)] [∀ i, DecidableEq (a.carrier i)] (A B : Packed a.carrier),
    A.scm.toMech.CompatPAG M0 → B.scm.toMech.CompatPAG M0 →
    (∀ v, 0 < A.scm.Q Finset.univ v) → (∀ v, 0 < B.scm.Q Finset.univ v) →
    A.scm.Q Finset.univ = B.scm.Q Finset.univ →
    ctfQ A.scm P (fun i j => a.interpret j (p i j)) (fun i => a.interpret i (t i)) T =
      ctfQ B.scm P (fun i j => a.interpret j (p i j)) (fun i => a.interpret i (t i)) T

def MecKernelIdentified (M0 : ADMG n) (T : Finset (Fin n)) : Prop :=
  ∀ (Y : Fin n → Type) [∀ i, Fintype (Y i)] [∀ i, Inhabited (Y i)] [∀ i, DecidableEq (Y i)]
    (A B : Packed Y),
    A.scm.toMech.CompatPAG M0 → B.scm.toMech.CompatPAG M0 →
    (∀ v, 0 < A.scm.Q Finset.univ v) → (∀ v, 0 < B.scm.Q Finset.univ v) →
    A.scm.Q Finset.univ = B.scm.Q Finset.univ → A.scm.Q T = B.scm.Q T

set_option maxHeartbeats 1400000 in
theorem mec_iff_primitive (hP : IsPAG P M0) :
    MecIdentified P M0 T p t ↔ PrimitiveIdentified (diagram M0) T p t := by
  classical
  constructor
  · intro hid a preserved g h b c inL inR m m' left right observed
    obtain ⟨r⟩ := left
    obtain ⟨s⟩ := right
    let _ : ∀ i, Inhabited (a.carrier i) := fun i => ⟨a.reference i⟩
    rw [← factor_eq a r hP inL, ← factor_eq a s hP inR]
    exact hid a preserved (pack r) (pack s) (pack_compatible r hP inL) (pack_compatible s hP inR)
      (observation_pos r) (observation_pos s)
      ((observation_eq r).trans (observed.trans (observation_eq s).symm))
  · intro hid a preserved _ _ A B ca cb pa pb observed
    rw [ctfQ_eq_fixP hP A.scm ca, ctfQ_eq_fixP hP B.scm cb, A.fixed, B.fixed]
    exact hid a preserved A.graph B.graph A.bid B.bid (A.member hP ca) (B.member hP cb)
      (A.model pa) (B.model pb) ⟨A.presentation pa⟩ ⟨B.presentation pb⟩
      (A.observation.symm.trans (observed.trans B.observation))

/-- A single name per variable is enough for the ordinary table.
Its interpretation can be any requested full row. -/
theorem mec_kernel_iff (hP : IsPAG P M0) :
    MecKernelIdentified M0 T ↔ KernelIdentified (diagram M0) T := by
  constructor
  · intro hid
    have cell : MecIdentified P M0 (Name := fun _ => Unit) T (fun _ _ => ()) (fun _ => ()) := by
      intro a _ _ _ A B ca cb pa pb observed
      have eq := congrFun (hid a.carrier A B ca cb pa pb observed) (fun i => a.interpret i ())
      rw [Q_eq_fixP, Q_eq_fixP] at eq
      rw [ctfQ_eq_fixP hP A.scm ca, ctfQ_eq_fixP hP B.scm cb]
      exact eq
    exact kernel_of_primitive ((isMAG_iff_baseMAG hP.1.wf).mp hP.1) ((mec_iff_primitive hP).mp cell)
  · intro hid Y _ _ _ A B ca cb pa pb observed
    rw [A.kernel, B.kernel]
    exact hid Y A.graph B.graph A.bid B.bid (A.member hP ca) (B.member hP cb)
      (A.model pa) (B.model pb) (A.observation.symm.trans (observed.trans B.observation))

/-- Theorem 1 with both comparisons on the finite Mec.SCM class. -/
theorem theorem1_mec [∀ i, Fintype (Name i)] (hP : IsPAG P M0)
    {rank : BucketRank (diagram M0)} (distinct : Function.Injective rank) (order : Ordered rank)
    {k : ℕ} (covers : ∀ w ∈ T, index rank w < k) :
    MecIdentified P M0 T p t ↔
      MecKernelIdentified M0 T ∧ Check1 P T (index rank) p t ∧
      ∃ vals, Check2 P T (index rank) p t vals k := by
  rw [mec_iff_primitive hP, mec_kernel_iff hP]
  exact theorem1 hP distinct order covers

#print axioms Packed.member
#print axioms Packed.clique
#print axioms Packed.reads
#print axioms Packed.fixed
#print axioms Packed.kernel
#print axioms Packed.observation
#print axioms Packed.model
#print axioms Packed.presentation
#print axioms mec_iff_primitive
#print axioms mec_kernel_iff
#print axioms theorem1_mec

end Mec.CtfMec.FactorId.ModelBridge
