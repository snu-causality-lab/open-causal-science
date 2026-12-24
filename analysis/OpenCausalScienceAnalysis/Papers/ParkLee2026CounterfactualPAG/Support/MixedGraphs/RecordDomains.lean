import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The alphabet at a vertex stores its base value and the full enlarged
parent tuple. The graph rank makes these dependent alphabets well founded. -/

namespace CtfLean.RecordDomains

open WorldTerms FiniteExogenous

universe u v
variable {Var : Type u}

noncomputable def Recorded (graph : Graph Var) (Value : Var → Type v) (x : Var) : Type (max u v) :=
  Value x × ((p : Var) → graph.parent p x → Recorded graph Value p)
termination_by graph.rank x
decreasing_by exact graph.parentBefore ‹graph.parent _ _›

variable (graph : Graph Var) (Value : Var → Type v)

noncomputable def shape (x : Var) :
    Recorded graph Value x ≃ Value x × ParentValues (Recorded graph Value) graph x :=
  Equiv.cast (by rw [Recorded])

private def parentValuesEquiv (x : Var) :
    ParentValues (Recorded graph Value) graph x ≃
      ((p : Subtype (fun p => graph.parent p x)) → Recorded graph Value p.val) where
  toFun row p := row p.val p.property
  invFun row p edge := row ⟨p, edge⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype Var] [∀ x, Fintype (Value x)]

@[instance_reducible]
noncomputable def finiteRecorded (x : Var) : Fintype (Recorded graph Value x) := by
  classical
  letI : ∀ p : Subtype (fun p => graph.parent p x), Fintype (Recorded graph Value p.val) :=
    fun p => finiteRecorded p.val
  letI : Fintype (ParentValues (Recorded graph Value) graph x) :=
    Fintype.ofEquiv _ (parentValuesEquiv graph Value x).symm
  exact Fintype.ofEquiv _ (shape graph Value x).symm
termination_by graph.rank x
decreasing_by exact graph.parentBefore p.property

open scoped BigOperators

/-- The product over the actual parent slots, including the empty product. -/
noncomputable def parentProduct (sizes : Var → ℕ) (x : Var) : ℕ := by
  classical
  exact ∏ p : {p : Var // graph.parent p x}, sizes p.val

noncomputable def recordedSize (x : Var) : ℕ :=
  @Fintype.card _ (finiteRecorded graph Value x)

/-- The cardinality of the actual recording alphabet is the base size
times the full product of enlarged parent sizes. -/
theorem recordedSize_eq (x : Var) :
    recordedSize graph Value x =
      Fintype.card (Value x) * parentProduct graph (recordedSize graph Value) x := by
  classical
  let _ : Fintype (Recorded graph Value x) := finiteRecorded graph Value x
  let _ : ∀ p : {p : Var // graph.parent p x}, Fintype (Recorded graph Value p.val) :=
    fun p => finiteRecorded graph Value p.val
  let _ : Fintype (ParentValues (Recorded graph Value) graph x) :=
    Fintype.ofEquiv _ (parentValuesEquiv graph Value x).symm
  change Fintype.card (Recorded graph Value x) = _
  rw [Fintype.card_congr (shape graph Value x), Fintype.card_prod]
  congr 1
  rw [Fintype.card_congr (parentValuesEquiv graph Value x)]
  exact Fintype.card_pi

/-- The graph-and-query bound from the base alphabet sizes in Appendix L. -/
noncomputable def queryBound (named terms : Var → ℕ) (x : Var) : ℕ :=
  recordedSize graph (fun y => Fin (max 2 (named y + 2 * terms y + 1))) x

theorem queryBound_eq (named terms : Var → ℕ) (x : Var) :
    queryBound graph named terms x =
      max 2 (named x + 2 * terms x + 1) * parentProduct graph (queryBound graph named terms) x := by
  unfold queryBound
  simpa only [Fintype.card_fin] using
    recordedSize_eq graph (fun y => Fin (max 2 (named y + 2 * terms y + 1))) x

/-- The bound dominates the sizes of the recorded alphabets whenever the base
alphabets fit their respective query bounds. -/
theorem recordedSize_le_queryBound (named terms : Var → ℕ)
    (baseRoom : ∀ x, Fintype.card (Value x) ≤ max 2 (named x + 2 * terms x + 1))
    (x : Var) : recordedSize graph Value x ≤ queryBound graph named terms x := by
  classical
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun x => recordedSize graph Value x ≤ queryBound graph named terms x) x ?_
  intro y ih
  rw [recordedSize_eq, queryBound_eq]
  apply Nat.mul_le_mul (baseRoom y)
  unfold parentProduct
  exact Finset.prod_le_prod (fun p _ => ih p.val (graph.parentBefore p.property))

#print axioms recordedSize_eq
#print axioms queryBound_eq
#print axioms recordedSize_le_queryBound

end CtfLean.RecordDomains
