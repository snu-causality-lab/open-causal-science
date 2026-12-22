import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointGlobalMarkov
import Mathlib.Probability.Independence.Conditional

/-! The ordered conditional-kernel form of DAG factorization on standard
Borel spaces. It does not require an independent-noise representation. -/

namespace NPAdjustment.JointKernelMarkov

open MeasureTheory ProbabilityTheory Filter
open OpenCausalScience OpenCausalScience.Probability OpenCausalScience.Moralization
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness (Conditioning)
open Adjustment.GlobalMarkov
open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.DagAdjustmentCompletion NPAdjustment.GlobalMarkovLink

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  [∀ i, Nonempty (E i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ∀ i, Ω → E i}

def earlierNonparents (G : DAG n) (v : Fin n) : CI.Mask n :=
  CI.diff (Discovery.predecessors G.rank v) (parentMask G v)

/-- Factorization in topological order, stated through regular conditional
kernels: the law at a vertex given its predecessors depends only on its
parents. The predecessor tuple is split into parents and the remainder. -/
structure ParentKernelLaw (μ : Measure Ω) [IsFiniteMeasure μ] (G : DAG n) (X : ∀ i, Ω → E i) : Prop where
  measurable : ∀ i, Measurable (X i)
  row : ∀ v,
    let c := tuple X (parentMask G v)
    let d := tuple X (earlierNonparents G v)
    condDistrib (X v) (fun ω => (c ω, d ω)) μ =ᵐ[μ.map (fun ω => (c ω, d ω))]
      (condDistrib (X v) c μ).prodMkRight (Coords E (earlierNonparents G v))

theorem ordered_local_markov {G : DAG n} (law : ParentKernelLaw μ G X) :
    Discovery.OrderedLocalMarkov G G.rank (ZeroInfo μ X) := by
  intro v
  let pa := parentMask G v
  let rest := earlierNonparents G v
  have ci := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    (law.measurable v) (measurable_tuple law.measurable rest)
    (measurable_tuple law.measurable pa)).mpr (law.row v)
  apply (zeroInfo_iff_condIndepFun μ law.measurable (CI.single v) rest pa).mpr
  have after := ci.symm.comp (measurable_fromSingle (E := E) v) measurable_id
  have exactTuple : tuple X (CI.single v) = fromSingle v ∘ X v :=
    funext (tuple_single v)
  rw [exactTuple]
  exact after

/-- The kernel formulation includes every observed structural law covered
by the earlier independent-noise interface. -/
theorem of_structural_model {G : DAG n} {N : Fin n → Type*}
    [∀ i, MeasurableSpace (N i)] [∀ i, StandardBorelSpace (N i)] [∀ i, Nonempty (N i)]
    {U : ∀ i, Ω → N i} {f : ∀ i, Coords E (parentMask G i) × N i → E i}
    (model : IsDagSCM μ G X U f) :
    ParentKernelLaw μ G X := by
  have measurable := measurable_of_scm model
  refine ⟨measurable, ?_⟩
  intro v
  let pa := parentMask G v
  let rest := earlierNonparents G v
  have ci := (zeroInfo_iff_condIndepFun μ measurable (CI.single v) rest pa).mp
    (local_markov model v)
  let projection : Coords E (CI.single v) → E v := fun t => t ⟨v, single_true.mpr rfl⟩
  have obs : X v = projection ∘ tuple X (CI.single v) := rfl
  have back : Measurable projection := measurable_pi_apply _
  apply (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    (measurable v) (measurable_tuple measurable rest)
    (measurable_tuple measurable pa)).mp
  rw [obs]
  exact (ci.comp back measurable_id).symm

/-- Conditional independence of arbitrary vertex tuples under the ordered
kernel factorization, without an independent-noise assumption. -/
theorem condIndep_of_separation {e : Rel (Fin n)} {rank : Fin n → ℕ}
    {ranked : ∀ {u v}, e u v → rank u < rank v}
    (law : ParentKernelLaw μ (toDAG e rank ranked) X) {A D C : Fin n → Prop}
    (AC : ∀ a, A a → ¬ C a) (AD : ∀ a, A a → ¬ D a) (DC : ∀ d, D d → ¬ C d)
    (separated : ∀ a, A a → ∀ d, D d → MSeparated (dagView e) C a d) :
    CondIndepFun (MeasurableSpace.comap (tuple X (mask C)) inferInstance)
      (measurable_tuple law.measurable _).comap_le
      (tuple X (mask A)) (tuple X (mask D)) μ := by
  let G := toDAG e rank ranked
  let Q : Query G := ⟨mask A, mask D, Conditioning.ofPredicate G (mask C)⟩
  have leftOutside : CI.Disjoint Q.left Q.condition.member := by
    intro a ha
    change mask C a = false
    rw [← Bool.not_eq_true, mask_true]
    exact AC a (mask_true.mp ha)
  have rightOutside : CI.Disjoint Q.right Q.condition.member := by
    intro d hd
    change mask C d = false
    rw [← Bool.not_eq_true, mask_true]
    exact DC d (mask_true.mp hd)
  have noConnection : ¬ Q.DConnection := by
    rintro ⟨a, d, ha, hd, connected⟩
    have aA : A a := mask_true.mp ha
    have dD : D d := mask_true.mp hd
    have distinct : a ≠ d := fun same => AD a aA (same.symm ▸ dD)
    exact separated a aA d dD
      ((dconnected_iff_mconnected distinct (AC a aA) (DC d dD)).mp connected)
  exact global_markov μ law.measurable G (ordered_local_markov law)
    toDAG_distinct_rank Q leftOutside rightOutside noConnection

end NPAdjustment.JointKernelMarkov

#print axioms NPAdjustment.JointKernelMarkov.ordered_local_markov
#print axioms NPAdjustment.JointKernelMarkov.of_structural_model
#print axioms NPAdjustment.JointKernelMarkov.condIndep_of_separation
