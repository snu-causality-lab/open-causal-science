import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.Nested

/-! A closed specialization with the original circle buckets. Lean chooses
a valid order and an enumeration of the free responses. The structural
zero branch ranges over every MAG in the equivalence class. -/
noncomputable section
namespace CtfLean.Graphical
open Mec Mec.CtfMec Merge Zero FactorId FactorId.ModelBridge FactorId.Assignment FactorId.Conflicts
open LabLean.Bridge.MecCtf LabLean.Pmg CutGeometry CutWorlds
open PAGSemanticCircleBuckets PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPExecution
open PAGRootedCompletion
open scoped Classical
variable {n : ℕ} {W : Type} {X : Fin n → Type} {P : PMG n} {M0 : ADMG n}

def order (hP : IsPAG P M0) := index (exists_order hP).choose
def size (hP : IsPAG P M0) := Finset.univ.sup (order hP) + 1

theorem bound (hP : IsPAG P M0) (x : Fin n) : order hP x < size hP :=
  Nat.lt_succ_of_le (Finset.le_sup (f := order hP) (Finset.mem_univ x))

theorem ordered (hP : IsPAG P M0) (T : Finset (Fin n)) :
    RetainedOrder (diagram M0) T (order hP) := by
  obtain ⟨inj,before,_⟩ := (exists_order hP).choose_spec
  refine ⟨fun x y _ _ => ⟨congrArg _,fun h => inj h⟩,?_⟩
  intro x y _ _ e
  by_cases eq : bucketOf (diagram M0) x = bucketOf (diagram M0) y
  · exact le_of_eq (congrArg (exists_order hP).choose eq)
  · exact le_of_lt (before x y e eq)

variable [∀ v, Fintype (X v)]
theorem factor (hP : IsPAG P M0) (T : Finset (Fin n))
    (p : Fin n → ∀ v, X v) (t : ∀ v, X v) :
    MecIdentified P M0 T p t ↔
      IsWhole (bucketOf (diagram M0)) T ∧
      execute (Ordinary.semanticTests (diagram M0)) (bucketOf (diagram M0)) Finset.univ T = true ∧
      Check1 P T (order hP) p t ∧
      ∃ v, Check2 P T (order hP) p t v (size hP) :=
  factor_iff hP (ordered hP T) (fun w _ => bound hP w) _ p t

variable [Fintype W] [∀ v, Inhabited (X v)]

def test (hP : IsPAG P M0) (N : Nested W X) : Prop :=
  N.Accepts P M0 (ofMAG ((isMAG_iff_baseMAG hP.1.wf).mp hP.1))
    (Ordinary.semanticTests _) (order hP) (size hP)
    (∀ M, MEC M0 M → ForcedConflict (N.past (Fintype.equivFin N.Free)) (diagPa M))

theorem nested (hP : IsPAG P M0) (N : Nested W X) :
    N.Identifiable M0 ↔ test hP N :=
  N.all_mags hP (ofMAG ((isMAG_iff_baseMAG hP.1.wf).mp hP.1))
    (ordered hP Finset.univ) (bound hP) (Ordinary.semanticTests _) (Fintype.equivFin N.Free)

#print axioms bound
#print axioms ordered
#print axioms factor
#print axioms nested
end CtfLean.Graphical
