import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.ModelBridge

/-!
# Nested conjunctions in the finite SCM model

The response plan and the compiled terms are evaluated on one common
exogenous draw. Injective interpretations rename all literal inputs and
requested outputs, leaving the identities of the suppliers unchanged.
-/
noncomputable section
namespace CtfLean.CutModels

open Mec Mec.CtfMec.CutSuccess Mec.CtfMec.FactorId.ModelBridge LabLean.Bridge.MecCtf
open WorldTerms KernelSemantics KernelFactorization RealWeights UniformEvidenceReduction
open TermRatioSemantics ComparisonCongruence FiniteProductLaw CliqueRootRecording.Presentation
open PAGStandardAugmentation PAGOrdinarySuccessAgreement FullPrimitiveWorldSemantics
open CutTerms
open scoped Classical

variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {s raw : Plan q} {P : PMG n} {M0 : ADMG n}

def renameQuery (a : NamedAlphabet X) (q : Query I B X) : Query I B a.carrier where
  owner := q.owner
  bucket := q.bucket
  queried := q.queried
  want v := a.interpret v (q.want v)
  pick := q.pick

def renamePlan (a : NamedAlphabet X) (s : Plan q) : Plan (renameQuery a q) :=
  fun i v => Sum.map (a.interpret v) id (s i v)

theorem rename_rewire (a : NamedAlphabet X) (swap : Rewire q raw s) :
    Rewire (renameQuery a q) (renamePlan a raw) (renamePlan a s) := by
  intro i v
  rcases swap i v with eq | ⟨j, asked, before, after⟩
  · exact .inl (congrArg (Sum.map (a.interpret v) id) eq)
  · refine .inr ⟨j, asked, ?_, ?_⟩
    · unfold renamePlan
      rw [before]
      rfl
    · unfold renamePlan
      rw [after]
      rfl

def prob (A : Packed X) (s : Plan q) : ℝ :=
  @SCM.P _ _ _ _ _ _ _ A.scm (Event s A.scm.toMech) (Classical.decPred _)

def Identified (_P : PMG n) (M0 : ADMG n) (q : Query I B X) (raw : Plan q) : Prop :=
  ∀ (a : NamedAlphabet X), NamesPreserved a →
    ∀ [∀ i, Inhabited (a.carrier i)] [∀ i, DecidableEq (a.carrier i)] (A B : Packed a.carrier),
    A.scm.toMech.CompatPAG M0 → B.scm.toMech.CompatPAG M0 →
    (∀ v, 0 < A.scm.Q Finset.univ v) → (∀ v, 0 < B.scm.Q Finset.univ v) →
    A.scm.Q Finset.univ = B.scm.Q Finset.univ →
      prob A (renamePlan a raw) = prob B (renamePlan a raw)

open DomainExtension (mapTerm)

variable {g : WorldTerms.Graph (Fin n)} {b : Fin n → Fin n → Prop}

def values (a : NamedAlphabet X) (s : Plan q) {State : Type}
    (M : Model a.carrier State g) (u : State) : Responses (renameQuery a q) :=
  fun i => (mapTerm a.interpret (expr q s g i)).eval M u

/-- Evaluating all the compiled terms on a common exogenous draw yields a
solution of the original equations with the renamed inputs. -/
theorem solves (a : NamedAlphabet X) (s : Plan q)
    {m : PositiveModel.{0,0} a.carrier g b}
    (r : CliqueRootRecording.Presentation m) (u : ∀ l : RootsOf r, r.PaddedRootValue l) :
    Solves (renamePlan a s) (pack r).scm.toMech u
      (values a s m.mechanism.toModel (r.encode (r.forgetPadding u))) := by
  let z := r.encode (r.forgetPadding u)
  let val := values a s m.mechanism.toModel z
  intro i
  change r.paddedSCM.toModel.mechanism (q.owner i) u
    (fun p _ => readSlot val (renamePlan a s i p)) =
    m.mechanism.toModel.mechanism (q.owner i) z
      (fun p edge => (mapTerm a.interpret (args q s g i p edge)).eval m.mechanism.toModel z)
  rw [r.padded_mechanism_eq]
  apply congrArg (m.mechanism.toModel.mechanism (q.owner i) z)
  funext p edge
  unfold renamePlan args
  cases h : s i p with
  | inl y => rfl
  | inr j =>
    obtain ⟨j,rfl⟩ := j
    change val j =
      (mapTerm a.interpret (build q s g (q.owner j) ⟨j,rfl⟩)).eval m.mechanism.toModel z
    rw [build]
    rfl

variable [Fintype I]

theorem wants_iff (a : NamedAlphabet X) (s : Plan q) {State : Type}
    (M : Model a.carrier State g) (u : State) :
    Wants (renameQuery a q) (values a s M u) ↔
      termEventHolds M u ((atoms q s g).map (renameAtom a.interpret)) := by
  constructor
  · intro wants record mem
    obtain ⟨old, included, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, asked, rfl⟩ := List.mem_map.mp included
    exact wants i (by simpa [renameQuery] using asked)
  · intro holds i hi
    have asked : q.queried i := hi
    exact holds (renameAtom a.interpret ⟨q.owner i, expr q s g i, q.want _⟩)
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, by simpa using asked, rfl⟩, rfl⟩)

theorem event_iff (a : NamedAlphabet X) (swap : Rewire q raw s)
    {m : PositiveModel.{0,0} a.carrier g b}
    (r : CliqueRootRecording.Presentation m) (u : ∀ l : RootsOf r, r.PaddedRootValue l) :
    Event (renamePlan a raw) (pack r).scm.toMech u ↔
      termEventHolds m.mechanism.toModel (r.encode (r.forgetPadding u))
        ((atoms q s g).map (renameAtom a.interpret)) := by
  let _ : ∀ i, Inhabited (a.carrier i) := fun i => ⟨a.reference i⟩
  refine ((rename_rewire a swap).event_iff (pack r).scm.toMech u).trans
    (Iff.trans ?_ (wants_iff a s m.mechanism.toModel (r.encode (r.forgetPadding u))))
  have solution := solves a s r u
  constructor
  · rintro ⟨alt, valid, wants⟩
    obtain ⟨_, _, unique⟩ := response_solution (renamePlan a s) (pack r).scm.toMech u
    exact (unique alt valid).trans (unique _ solution).symm ▸ wants
  · exact fun h => ⟨_, solution, h⟩

theorem prob_eq (a : NamedAlphabet X) (swap : Rewire q raw s)
    {m : PositiveModel.{0,0} a.carrier g b} (r : CliqueRootRecording.Presentation m) :
    prob (pack r) (renamePlan a raw) =
      termProbability m ((atoms q s g).map (renameAtom a.interpret)) := by
  let _ := r.paddedRootFinite
  let _ := r.paddedRootDecidableEq
  let _ := r.paddedValueFinite
  let holds := fun u => termEventHolds m.mechanism.toModel u
    ((atoms q s g).map (renameAtom a.interpret))
  change finiteMass (productWeight r.paddedWeight) (Event (renamePlan a raw) (pack r).scm.toMech) =
    mass m.law holds
  rw [← r.padded_mass_pullback_eq holds, paddedLaw, ofProduct_mass]
  exact congrArg (finiteMass (productWeight r.paddedWeight))
    (funext fun u => propext (event_iff a swap r u))

/-- A rational counterpair for the normalized response plan also
separates the event before consistency rewiring, in two actual finite
SCMs with the same positive observational table. -/
theorem not_identified (hP : IsPAG P M0) (swap : Rewire q raw s)
    (witness : Witness (diagram M0) q s) : ¬ Identified P M0 q raw := by
  intro hid
  obtain ⟨graph, bid, member, a, preserved, m, m', ⟨r,_⟩, ⟨r',_⟩, _, _, same, diff⟩ := witness
  let _ : ∀ i, Inhabited (a.carrier i) := fun i => ⟨a.reference i⟩
  have observed := congrFun same ()
  unfold RealWeights.supplied observationMenu at observed
  have scope : (fun x => x ∈ (Finset.univ : Finset (Fin n)).toList) =
      (· ∈ (Finset.univ : Finset (Fin n))) := funext fun _ => propext Finset.mem_toList
  rw [scope, full_kernel_is_observation, full_kernel_is_observation] at observed
  apply diff
  rw [← prob_eq a swap r, ← prob_eq a swap r']
  exact hid a preserved (pack r) (pack r') (pack_compatible r hP member)
    (pack_compatible r' hP member) (observation_pos r) (observation_pos r')
    ((observation_eq r).trans (observed.trans (observation_eq r').symm))

#print axioms rename_rewire
#print axioms solves
#print axioms wants_iff
#print axioms event_iff
#print axioms prob_eq
#print axioms not_identified

end CtfLean.CutModels
