import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Assignment
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Ordinary
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Conflicts

/-!
# Independent roots and the graphical assignment formula

Convert a positive model equipped with a finite product-root presentation to
a Mec.SCM. Harmless unit roots realize all listed bidirected edges.
The constructed SCM preserves the diagram, every Q cell, and each factor
with one specified input per variable.
-/

namespace Mec.CtfMec.FactorId.ModelBridge

open Mec LabLean.Bridge.MecCtf
open CtfLean CtfLean.BowDownward CtfLean.LatentProjection
open CtfLean.WorldTerms CtfLean.KernelSemantics CtfLean.KernelFactorization
open CtfLean.FiniteProductLaw CtfLean.RealWeights CtfLean.UniformEvidenceReduction
open CtfLean.PAGStandardAugmentation CtfLean.PAGOrdinarySuccessAgreement
open CtfLean.Ordinary
open CtfLean.CliqueRootRecording.Presentation
open private padded_clique from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootProjection

variable {n : ℕ} {X : Fin n → Type} {g : WorldTerms.Graph (Fin n)} {b : Fin n → Fin n → Prop}
variable {m : PositiveModel.{0,0} X g b} {P : PMG n} {M0 : ADMG n}

abbrev RootsOf (r : CliqueRootRecording.Presentation m) :=
  r.Root ⊕ CliqueRootRecording.Presentation.EdgeRoot b

/-- Fix the observed domains while bundling the three exogenous instances. -/
structure Packed (X : Fin n → Type) where
  L : Type
  U : L → Type
  [fL : Fintype L]
  [dL : DecidableEq L]
  [fU : ∀ l, Fintype (U l)]
  scm : SCM n X L U

attribute [instance] Packed.fL Packed.dL Packed.fU

noncomputable def equations (r : CliqueRootRecording.Presentation m) :
    Mech n X (RootsOf r) r.PaddedRootValue := by
  classical
  letI := r.paddedRootFinite
  exact {
    pa := fun i => Finset.univ.filter (fun j => g.parent j i)
    ex := fun i => Finset.univ.filter (fun l => r.paddedScope l i)
    rank := g.rank
    pa_rank := fun h => g.parentBefore (Finset.mem_filter.mp h).2
    f := fun i v u => r.paddedSCM.toModel.mechanism i u (fun j _ => v j)
    f_pa := fun i _ _ u h => congrArg (r.paddedSCM.toModel.mechanism i u)
      (funext fun j => funext fun hj => h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    f_ex := fun i v _ _ h => congrArg
      (fun a => r.paddedSCM.mechanism i a (fun j _ => v j))
      (funext fun l => h l.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.property⟩))
  }

noncomputable def pack (r : CliqueRootRecording.Presentation m) : Packed X :=
  letI := r.paddedRootFinite
  letI := r.paddedRootDecidableEq
  letI := r.paddedValueFinite
  { L := RootsOf r
    U := r.PaddedRootValue
    fL := r.paddedRootFinite
    dL := r.paddedRootDecidableEq
    fU := r.paddedValueFinite
    scm := { equations r with
      p := r.paddedWeight
      p_nonneg := r.paddedWeight_nonnegative
      p_sum := r.paddedWeight_normalized } }

theorem diagram_eq (r : CliqueRootRecording.Presentation m)
    (symmetric : ∀ x y, b x y → b y x) (loopless : ∀ x, ¬ b x x) :
    diagram (pack r).scm.toMech.diag = ⟨g.parent, b⟩ := by
  have pa (i j : Fin n) : j ∈ (pack r).scm.toMech.pa i ↔ g.parent j i := by
    simp only [pack, equations, Finset.mem_filter, Finset.mem_univ, true_and]
  have ex (i : Fin n) (l : RootsOf r) :
      l ∈ (pack r).scm.toMech.ex i ↔ r.paddedScope l i := by
    classical
    let _ := r.paddedRootFinite
    change l ∈ (Finset.univ.filter fun x : RootsOf r => r.paddedScope x i) ↔ _
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have dir : (diagram (pack r).scm.toMech.diag).directed = g.parent := by
    funext j i
    exact propext ((pack r).scm.toMech.diag_dir.trans (pa i j))
  have bi : (diagram (pack r).scm.toMech.diag).bidirected = b := by
    funext i j
    apply propext
    change (pack r).scm.toMech.diag.bi i j = true ↔ b i j
    simp only [Mech.diag, decide_eq_true_eq]
    constructor
    · rintro ⟨ne, l, both⟩
      obtain ⟨hi, hj⟩ := Finset.mem_inter.mp both
      exact padded_clique r symmetric l i j ne ((ex i l).mp hi) ((ex j l).mp hj)
    · intro edge
      let root : RootsOf r := .inr ⟨(i,j), edge⟩
      exact ⟨fun e => loopless i (e.symm ▸ edge), root, Finset.mem_inter.mpr
        ⟨(ex i root).mpr (.inl rfl), (ex j root).mpr (.inr rfl)⟩⟩
  exact congrArg₂ Diagram.mk dir bi

/-- A causal diagram and its projection determine both marks of the MAG. -/
theorem mag_eq {D : ADMG n} (wf : D.WF) {mag : Diagram (Fin n)}
    (compatible : LEGResponseRepresentation.CompatibleWith mag (diagram D)) :
    D.mag = ofDiagram mag := by
  have calculated := projectsTo_mag wf
  apply ADMG.ext_iff'.mpr
  constructor
  · funext i j
    apply Bool.eq_iff_iff.mpr
    rw [ofDiagram_dir]
    exact (calculated.directed i j).symm.trans (compatible.projects.directed i j)
  · funext i j
    apply Bool.eq_iff_iff.mpr
    rw [ofDiagram_bi]
    have shared : Spouses (diagram D.mag) i j ↔ Spouses mag i j :=
      (calculated.bidirected i j).symm.trans (compatible.projects.bidirected i j)
    constructor
    · exact fun edge => shared.mp (.inl edge)
    · intro edge
      rcases shared.mpr edge with left | right
      · exact left
      · change D.mag.bi j i = true at right
        simp only [ADMG.mag, decide_eq_true_eq] at right ⊢
        exact ⟨insep_symm wf right.1, right.2.2, right.2.1⟩

theorem pack_compatible (r : CliqueRootRecording.Presentation m) (hP : IsPAG P M0)
    (member : DiagramInClass (diagram M0) g b) : (pack r).scm.toMech.CompatPAG M0 := by
  obtain ⟨mag, valid, same, compatible⟩ := member
  have actual : LEGResponseRepresentation.CompatibleWith mag (diagram (pack r).scm.toMech.diag) := by
    rw [diagram_eq r compatible.symmetric compatible.irreflexive]
    exact compatible
  show MEC M0 (pack r).scm.toMech.diag.mag
  rw [mag_eq (pack r).scm.toMech.diag_wf actual]
  exact mec_ofDiagram hP.1 valid (LEGMarkSelection.MarkovEquivalent.symm same)

/-- Compare arbitrary fixed input rows and output requirements, one per
vertex, without requiring the parent values to agree across equations. -/
theorem fixed_eq (r : CliqueRootRecording.Presentation m)
    (p : Fin n → Valuation X) (t : Valuation X) (T : Finset (Fin n)) :
    fixP (pack r).scm p t T =
      mass m.law (fun u => ∀ i ∈ T, m.mechanism.toModel.mechanism i u (fun j _ => p i j) = t i) := by
  let _ := r.paddedRootFinite
  let _ := r.paddedRootDecidableEq
  let _ := r.paddedValueFinite
  let event (u : m.State) := ∀ i ∈ T, m.mechanism.toModel.mechanism i u (fun j _ => p i j) = t i
  change finiteMass (productWeight r.paddedWeight)
    (fun u => ∀ i ∈ T, r.paddedSCM.toModel.mechanism i u (fun j _ => p i j) = t i) =
    mass m.law event
  rw [← r.padded_mass_pullback_eq event, paddedLaw, ofProduct_mass]
  simp only [r.padded_mechanism_eq, event]

theorem kernel_eq [∀ i, Fintype (X i)] [∀ i, Inhabited (X i)] [∀ i, DecidableEq (X i)]
    (r : CliqueRootRecording.Presentation m) (T : Finset (Fin n)) :
    (pack r).scm.Q T = kernelMass m.mechanism.toModel m.law (· ∈ T) := by
  classical
  funext v
  rw [Q_eq_fixP, fixed_eq]
  unfold mass kernelMass
  refine @eventMass_eq_of_equivalence m.State ℝ _ _ _ _ m.law _ _
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
  intro state
  exact (@kernel_event_iff_parent_constraints (Fin n) X m.State g m.mechanism.toModel
    state (· ∈ T) (fun _ => Classical.propDecidable _) v).symm

theorem observation_eq [∀ i, Fintype (X i)] [∀ i, Inhabited (X i)] [∀ i, DecidableEq (X i)]
    (r : CliqueRootRecording.Presentation m) :
    (pack r).scm.Q Finset.univ = observedMass m.mechanism.toModel m.law :=
  (kernel_eq r _).trans (full_kernel_is_observation _ _)

theorem observation_pos [∀ i, Fintype (X i)] [∀ i, Inhabited (X i)] [∀ i, DecidableEq (X i)]
    (r : CliqueRootRecording.Presentation m) (v : Valuation X) :
    0 < (pack r).scm.Q Finset.univ v := by
  rw [observation_eq]
  exact m.positive v

open CtfLean.PAGUnnestedPrefixContexts
open Mec.CtfMec.FactorId.Assignment

variable {Name : Fin n → Type} {T : Finset (Fin n)} {p : Fin n → Valuation Name}
variable {t : Valuation Name} {v : ℕ → Valuation Name} {k : ℕ}

theorem factor_eq (a : NamedAlphabet Name) [∀ i, Inhabited (a.carrier i)]
    [∀ i, DecidableEq (a.carrier i)]
    {model : PositiveModel.{0,0} a.carrier g b}
    (r : CliqueRootRecording.Presentation model) (hP : IsPAG P M0)
    (member : DiagramInClass (diagram M0) g b)
    (p : Fin n → Valuation Name) (t : Valuation Name) (T : Finset (Fin n)) :
    ctfQ (pack r).scm P (fun x j => a.interpret j (p x j)) (fun x => a.interpret x (t x)) T =
      factorMass a model T p t := by
  rw [ctfQ_eq_fixP hP _ (pack_compatible r hP member)]
  exact fixed_eq r _ _ _

set_option maxHeartbeats 1200000 in
/-- Sufficiency for the same independent-root predicate as necessity.
Both models realize the named labels in the same finite alphabet. -/
theorem primitive_of_checks (hP : IsPAG P M0) (identified : KernelIdentified (diagram M0) T)
    {rank : BucketRank (diagram M0)} (order : Ordered rank)
    (covers : ∀ w ∈ T, index rank w < k)
    (one : Check1 P T (index rank) p t) (two : Check2 P T (index rank) p t v k) :
    PrimitiveIdentified (diagram M0) T p t := by
  classical
  intro a _ left right bid bid' inL inR mL mR rootsL rootsR observed
  obtain ⟨r⟩ := rootsL
  obtain ⟨s⟩ := rootsR
  let _ : ∀ i, Inhabited (a.carrier i) := fun i => ⟨a.reference i⟩
  have agree : (pack r).scm.Q T = (pack s).scm.Q T :=
    (kernel_eq r T).trans ((identified a.carrier left right bid bid' inL inR mL mR observed).trans
      (kernel_eq s T).symm)
  rw [← factor_eq a r hP inL, ← factor_eq a s hP inR]
  refine identified_from_kernel hP (pack r).scm (pack s).scm
    (pack_compatible r hP inL) (pack_compatible s hP inR)
    (observation_pos r) (observation_pos s) agree order (v := fun i j => a.interpret j (v i j))
    covers ?_ ?_
  · intro j hj x hx level edge
    exact congrArg (a.interpret x) (one j hj x hx level edge)
  · intro i hi j hj
    obtain ⟨out, args⟩ := two i hi j hj
    exact ⟨congrArg (a.interpret j) out,
      fun w edge external => congrArg (a.interpret w) (args w edge external)⟩

/-- Theorem 1 for any injective topological ranking of the original
circle buckets, with all retained ranks below the prefix bound. -/
theorem theorem1 [∀ i, Fintype (Name i)]
    (hP : IsPAG P M0) {rank : BucketRank (diagram M0)}
    (distinct : Function.Injective rank) (order : Ordered rank)
    (covers : ∀ w ∈ T, index rank w < k) :
    PrimitiveIdentified (diagram M0) T p t ↔
      KernelIdentified (diagram M0) T ∧ Check1 P T (index rank) p t ∧
      ∃ vals, Check2 P T (index rank) p t vals k := by
  refine ⟨fun hid => Conflicts.theorem1_necessity hP distinct order hid k, ?_⟩
  rintro ⟨ordinary, one, vals, two⟩
  exact primitive_of_checks hP ordinary order covers one two

#print axioms diagram_eq
#print axioms mag_eq
#print axioms pack_compatible
#print axioms fixed_eq
#print axioms kernel_eq
#print axioms observation_eq
#print axioms observation_pos
#print axioms factor_eq
#print axioms primitive_of_checks
#print axioms theorem1

end Mec.CtfMec.FactorId.ModelBridge
