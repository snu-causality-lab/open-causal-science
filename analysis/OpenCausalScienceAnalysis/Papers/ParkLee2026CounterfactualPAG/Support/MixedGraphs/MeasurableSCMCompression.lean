import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableCompression
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RealWeights
import Mathlib.Data.Fintype.Pi

/-! The original measurable model class in Evidence Appendix C, and its
bridge to the finite real-weight SCMs used by the identification proofs. -/

namespace CtfLean.MeasurableSCMCompression

open MeasureTheory ProbabilityTheory
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization MeasurableCompression

universe v w
variable {Var : Type} {Value : Var → Type v} {graph : Graph Var}
variable {bidirected : Var → Var → Prop}

/-- A compatible SCM with an arbitrary measurable exogenous space. Local
coordinates can be overlapping projections of its single joint state. -/
structure SCM (Value : Var → Type v) (graph : Graph Var)
    (bidirected : Var → Var → Prop) where
  State : Type w
  stateSpace : MeasurableSpace State
  mechanism : LocalModel.{0, v, w, w} Value State graph
  localSpace : ∀ x, MeasurableSpace (mechanism.Local x)
  law : @Measure State stateSpace
  total : @IsProbabilityMeasure State stateSpace law
  projectMeasurable : ∀ x, @Measurable State (mechanism.Local x) stateSpace (localSpace x)
    (mechanism.project x)
  tableMeasurable : ∀ x, @Measurable (mechanism.Local x) (ResponseTable Value graph x)
    (localSpace x) ⊤ (mechanism.mechanism x)
  independent :
    let : MeasurableSpace State := stateSpace
    let : ∀ x, MeasurableSpace (mechanism.Local x) := localSpace
    ∀ left right, Nonadjacent bidirected left right →
      IndepFun (mechanism.stateBlock left) (mechanism.stateBlock right) law

noncomputable def SCM.eventMass (m : SCM.{v, w} Value graph bidirected) : EventMass m.State ℝ :=
  @realMass m.State m.stateSpace m.law

noncomputable def SCM.responseLaw (m : SCM.{v, w} Value graph bidirected) :
    EventMass (ResponseState Value graph) ℝ :=
  pushforward m.eventMass (responseState m.mechanism.toModel)

noncomputable def SCM.hardMass (m : SCM.{v, w} Value graph bidirected)
    (hard : HardIntervention Value) (event : Valuation Value → Prop) : ℝ :=
  m.eventMass (fun state => event (runHard m.mechanism.toModel state hard))

noncomputable def SCM.kernel (m : SCM.{v, w} Value graph bidirected)
    (retained : Var → Prop) (row : Valuation Value) : ℝ := by
  classical
  exact m.hardMass (clampOutside retained row) (fun outcome => ∀ x, retained x → outcome x = row x)

noncomputable def SCM.observed (m : SCM.{v, w} Value graph bidirected) (row : Valuation Value) : ℝ :=
  m.hardMass (fun _ => none) (fun outcome => ∀ x, outcome x = row x)

noncomputable def SCM.termMass (m : SCM.{v, w} Value graph bidirected)
    (atoms : List (TermAtom Value graph)) : ℝ :=
  m.eventMass (fun state => termEventHolds m.mechanism.toModel state atoms)

noncomputable def SCM.nestedMass (m : SCM.{v, w} Value graph bidirected)
    {n : Nat} (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) : ℝ :=
  m.eventMass (fun state => worldEventHolds (runWorld (runHard m.mechanism.toModel state) plan) atoms)

noncomputable def SCM.conditional (m : SCM.{v, w} Value graph bidirected)
    (outcome evidence : List (TermAtom Value graph)) : ℝ :=
  m.termMass (outcome ++ evidence) / m.termMass evidence

abbrev PositiveSCM (Value : Var → Type v) (graph : Graph Var)
    (bidirected : Var → Var → Prop) :=
  {m : SCM.{v, w} Value graph bidirected // ∀ row, 0 < m.observed row}

noncomputable def SCM.supplied {Experiment : Type} (experiments : Experiment → List Var)
    (m : SCM.{v, w} Value graph bidirected) : Experiment → Valuation Value → ℝ :=
  fun q row => m.kernel (fun x => x ∈ experiments q) row

/-- The local exogenous variable at each vertex is now exactly its own
response table, with no other vertex's table among its arguments. -/
def tableLocalModel (Value : Var → Type v) (graph : Graph Var) :
    LocalModel.{0, v, v, v} Value (ResponseState Value graph) graph where
  Local := ResponseTable Value graph
  project x tables := tables x
  mechanism _ table := table

@[instance_reducible]
private noncomputable def fintypeOfEnumeration {A : Type*} (enumeration : Enumerated A) : Fintype A := by
  classical
  exact Fintype.ofList (Classical.choose enumeration) (Classical.choose_spec enumeration)

section Compress

variable (vertices : Enumerated Var) (domains : ∀ x, Enumerated (Value x)) (reference : Valuation Value)
variable (m : SCM.{v, w} Value graph bidirected)

include vertices domains reference in
/-- The model's full response law is finite and preserves all graph-block
independences, including those with more than one vertex per block. -/
theorem exists_finite_responseLaw :
    ∃ law : FiniteLaw (ResponseState Value graph) ℝ,
      mass law = m.responseLaw ∧ TermDAGEvaluation.Compatible (tableLocalModel Value graph) law bidirected := by
  classical
  let : MeasurableSpace m.State := m.stateSpace
  let : IsProbabilityMeasure m.law := m.total
  let : ∀ x, MeasurableSpace (m.mechanism.Local x) := m.localSpace
  let : Fintype Var := fintypeOfEnumeration vertices
  let : ∀ x, Fintype (ResponseTable Value graph x) :=
    fun x => fintypeOfEnumeration (response_table_finite vertices domains reference x)
  let : ∀ x, MeasurableSpace (ResponseTable Value graph x) := fun _ => ⊤
  let : ∀ block, MeasurableSpace (ResponseBlock Value graph block) := fun _ => inferInstance
  let : ∀ block, DiscreteMeasurableSpace (ResponseBlock Value graph block) := fun _ => inferInstance
  have hMechanism (x : Var) : Measurable (m.mechanism.mechanism x) := m.tableMeasurable x
  exact exists_measurable_compatible_response_law m.law m.mechanism
    (measurable_responseState m.mechanism m.projectMeasurable hMechanism)
    vertices domains reference bidirected (measurable_blockTables m.mechanism hMechanism) m.independent

noncomputable def finiteLaw : FiniteLaw (ResponseState Value graph) ℝ :=
  Classical.choose (exists_finite_responseLaw vertices domains reference m)

theorem finiteLaw_mass : mass (finiteLaw vertices domains reference m) = m.responseLaw :=
  (Classical.choose_spec (exists_finite_responseLaw vertices domains reference m)).1

theorem finiteLaw_compatible :
    TermDAGEvaluation.Compatible (tableLocalModel Value graph) (finiteLaw vertices domains reference m)
      bidirected :=
  (Classical.choose_spec (exists_finite_responseLaw vertices domains reference m)).2

theorem finiteLaw_hardMass (hard : HardIntervention Value) (event : Valuation Value → Prop) :
    mass (finiteLaw vertices domains reference m)
        (fun tables => event (runHard (tableLocalModel Value graph).toModel tables hard)) =
      m.hardMass hard event := by
  rw [finiteLaw_mass]
  exact hard_mass_compression m.mechanism.toModel m.eventMass hard event

theorem finiteLaw_kernel (retained : Var → Prop) (row : Valuation Value) :
    kernelMass (tableLocalModel Value graph).toModel (finiteLaw vertices domains reference m) retained row =
      m.kernel retained row := by
  classical
  exact finiteLaw_hardMass vertices domains reference m (clampOutside retained row)
    (fun outcome => ∀ x, retained x → outcome x = row x)

theorem finiteLaw_observed (row : Valuation Value) :
    observedMass (tableLocalModel Value graph).toModel (finiteLaw vertices domains reference m) row =
      m.observed row :=
  finiteLaw_hardMass vertices domains reference m (fun _ => none) (fun outcome => ∀ x, outcome x = row x)

theorem finiteLaw_termMass (atoms : List (TermAtom Value graph)) :
    mass (finiteLaw vertices domains reference m)
        (fun tables => termEventHolds (tableLocalModel Value graph).toModel tables atoms) =
      m.termMass atoms := by
  rw [finiteLaw_mass]
  exact term_event_mass_compression m.mechanism.toModel m.eventMass atoms

theorem finiteLaw_nestedMass {n : Nat} (plan : WorldPlan Value n)
    (atoms : List (WorldAtom Value n)) :
    mass (finiteLaw vertices domains reference m)
        (fun tables => worldEventHolds (runWorld (runHard (tableLocalModel Value graph).toModel tables)
          plan) atoms) = m.nestedMass plan atoms := by
  rw [finiteLaw_mass]
  exact world_event_mass_compression m.mechanism.toModel m.eventMass plan atoms

/-- Compression lands in the positive finite real-weight SCM class used by
the fixed-domain identification theorem. -/
noncomputable def compress (m : PositiveSCM.{v, w} Value graph bidirected) :
    RealWeights.PositiveModel.{v, v} Value graph bidirected where
  State := ResponseState Value graph
  mechanism := tableLocalModel Value graph
  law := finiteLaw vertices domains reference m.val
  independent := finiteLaw_compatible vertices domains reference m.val
  positive row := (finiteLaw_observed vertices domains reference m.val row).symm ▸ m.property row

@[instance_reducible]
noncomputable def compressedFintype (m : PositiveSCM.{v, w} Value graph bidirected) :
    Fintype (compress vertices domains reference m).State :=
  fintypeOfEnumeration (response_state_finite vertices domains reference)

theorem compressed_responseLaw (m : PositiveSCM.{v, w} Value graph bidirected) :
    pushforward (mass (compress vertices domains reference m).law)
        (responseState (compress vertices domains reference m).mechanism.toModel) = m.val.responseLaw :=
  finiteLaw_mass vertices domains reference m.val

theorem compressed_supplied {Experiment : Type} (m : PositiveSCM.{v, w} Value graph bidirected)
    (experiments : Experiment → List Var) :
    RealWeights.supplied experiments (compress vertices domains reference m) =
      m.val.supplied experiments := by
  funext experiment row
  exact finiteLaw_kernel vertices domains reference m.val _ _

theorem compressed_conditional (m : PositiveSCM.{v, w} Value graph bidirected)
    (outcome evidence : List (TermAtom Value graph)) :
    (mass (compress vertices domains reference m).law
        (fun state => termEventHolds (compress vertices domains reference m).mechanism.toModel state
          (outcome ++ evidence)) /
      mass (compress vertices domains reference m).law
        (fun state => termEventHolds (compress vertices domains reference m).mechanism.toModel state
          evidence)) = m.val.conditional outcome evidence :=
  congrArg₂ (· / ·) (finiteLaw_termMass vertices domains reference m.val (outcome ++ evidence))
    (finiteLaw_termMass vertices domains reference m.val evidence)

end Compress

#print axioms exists_finite_responseLaw
#print axioms finiteLaw_hardMass
#print axioms finiteLaw_nestedMass
#print axioms compressed_responseLaw
#print axioms compressed_supplied
#print axioms compressed_conditional

end CtfLean.MeasurableSCMCompression
