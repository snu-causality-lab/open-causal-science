import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledCumulantGrid
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledCumulantOpen
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteMomentExpansion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TriangularHomeomorphism

namespace CtfLean.ControlledTau

open WorldTerms FiniteExogenous CompleteMomentLabels CompleteMomentExpansion
open ControlledCumulantMap TriangularCoordinates
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {admissible : Finset V → Prop}

abbrev Key (reference : Valuation Value) :=
  Σ B : Block admissible, Corner (graph := graph) reference B.val

abbrev rank (reference : Valuation Value)
    (i : Key (admissible := admissible) (graph := graph) reference) : Nat := i.1.val.card

abbrev Part (admissible : Finset V → Prop) (C : Finset V) :=
  {p : Finset (Finset V) // AdmissiblePartition admissible C p}

noncomputable instance partFintype (admissible : Finset V → Prop) (C : Finset V) :
    Fintype (Part admissible C) := by
  classical
  unfold Part
  infer_instance

abbrev pieceBlock {C : Finset V} (p : Part admissible C) (piece : ↥p.val) : Block admissible :=
  ⟨piece.val, p.property.2 piece.val piece.property⟩

omit [Fintype V] [DecidableEq V] in
private theorem piece_subset {C : Finset V} (p : Part admissible C) (piece : ↥p.val) :
    piece.val ⊆ C := by
  intro v member
  exact (p.property.1.2.2 v).mpr ⟨piece.val, piece.property, member⟩

omit [Fintype V] in
private theorem piece_card_lt {C : Finset V} (p : Part admissible C)
    (proper : p.val ≠ {C}) (piece : ↥p.val) :
    piece.val.card < C.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨piece_subset p piece, ?_⟩
  intro full
  apply proper
  ext D
  constructor
  · intro hD
    apply Finset.mem_singleton.mpr
    by_contra diff
    have apart := p.property.1.2.1 D hD piece.val piece.property (by simpa only [full] using diff)
    obtain ⟨v, hv⟩ := p.property.1.1 D hD
    exact (Finset.disjoint_left.mp apart) hv
      (full.symm ▸ piece_subset p ⟨D, hD⟩ hv)
  · intro hD
    have same : D = C := Finset.mem_singleton.mp hD
    exact Eq.mp (congrArg (fun B : Finset V => B ∈ p.val) (full.trans same.symm)) piece.property

private def topPart (C : Block admissible) (nonempty : C.val.Nonempty) : Part admissible C.val := by
  refine ⟨{C.val}, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro D hD
    rwa [Finset.mem_singleton.mp hD]
  · intro P hP Q hQ different
    exact False.elim (different ((Finset.mem_singleton.mp hP).trans (Finset.mem_singleton.mp hQ).symm))
  · intro v
    simp
  · intro D hD
    simpa only [Finset.mem_singleton.mp hD] using C.property

noncomputable def readBlock (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ)
    (B : Block admissible) (x : Valuation Value) : ℝ :=
  blockMap reference B.val (blockLift reference different B.val (fun corner => kappa ⟨B, corner⟩)) x

private noncomputable def basisCell {X : Type} (j : X) (i : X) : ℝ := by
  classical
  exact if i = j then 1 else 0

private noncomputable def readCoefficient (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (B : Block admissible) (x : Valuation Value)
    (corner : Corner (graph := graph) reference B.val) : ℝ :=
  blockMap reference B.val (blockLift reference different B.val (basisCell corner)) x

private theorem readBlock_eq_sum (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ)
    (B : Block admissible) (x : Valuation Value) :
    readBlock reference different kappa B x =
      ∑ corner, kappa ⟨B, corner⟩ * readCoefficient reference different B x corner := by
  classical
  unfold readBlock readCoefficient blockMap blockLift
  simp only [basisCell, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private def sumExpr {A I : Type} (xs : List A) (p : A → PolynomialExpr ℝ I) :
    PolynomialExpr ℝ I :=
  xs.foldr (fun a rest => .add (p a) rest) (.constant 0)

private def prodExpr {A I : Type} (xs : List A) (p : A → PolynomialExpr ℝ I) :
    PolynomialExpr ℝ I :=
  xs.foldr (fun a rest => .mul (p a) rest) (.constant 1)

private theorem eval_sumExpr {A I : Type} (xs : List A) (p : A → PolynomialExpr ℝ I)
    (coeff : I → ℝ) :
    (sumExpr xs p).eval id coeff = (xs.map fun a => (p a).eval id coeff).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumExpr, PolynomialExpr.eval, ← ih]

private theorem eval_prodExpr {A I : Type} (xs : List A) (p : A → PolynomialExpr ℝ I)
    (coeff : I → ℝ) :
    (prodExpr xs p).eval id coeff = (xs.map fun a => (p a).eval id coeff).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [prodExpr, PolynomialExpr.eval, ← ih]

/-- Symbolic moment of a full row, with the singleton uncentering
offsets supplied by `baseline`. -/
noncomputable def rowMoment (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ)
    (B : Block admissible) (x : Valuation Value) : ℝ :=
  ∑ p : Part admissible B.val, ∏ piece : ↥p.val,
    (readBlock reference different kappa (pieceBlock p piece) x + baseline (pieceBlock p piece))

private noncomputable def smallerBlockTerm (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (i : Key (admissible := admissible) (graph := graph) reference)
    (B : Block admissible) (smaller : B.val.card < i.1.val.card) :
    PolynomialExpr ℝ (Lower (rank reference) i) :=
  .add (.constant (baseline B))
    (sumExpr (Finset.univ : Finset (Corner (graph := graph) reference B.val)).toList
      (fun corner => .mul (.constant (readCoefficient reference different B
          (cornerValuation reference i.1.val i.2) corner))
        (.var ⟨⟨B, corner⟩, smaller⟩)))

private theorem eval_smallerBlockTerm (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (i : Key (admissible := admissible) (graph := graph) reference)
    (B : Block admissible) (smaller : B.val.card < i.1.val.card)
    (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ) :
    (smallerBlockTerm reference different baseline i B smaller).eval id (fun j => kappa j.val) =
      readBlock reference different kappa B (cornerValuation reference i.1.val i.2) + baseline B := by
  unfold smallerBlockTerm
  rw [PolynomialExpr.eval, eval_sumExpr, Finset.sum_map_toList, readBlock_eq_sum]
  simp only [PolynomialExpr.eval, id_eq]
  rw [add_comm (baseline B)]
  apply congrArg (fun x => x + baseline B)
  apply Finset.sum_congr rfl
  intro corner _
  exact mul_comm _ _

private noncomputable def properPartitionTerm (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (i : Key (admissible := admissible) (graph := graph) reference)
    (p : Part admissible i.1.val) :
    PolynomialExpr ℝ (Lower (rank reference) i) := by
  classical
  exact if proper : p.val ≠ {i.1.val} then
    prodExpr (Finset.univ : Finset ↥p.val).toList (fun piece =>
      smallerBlockTerm reference different baseline i (pieceBlock p piece) (piece_card_lt p proper piece))
    else .constant 0

private theorem eval_properPartitionTerm (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (i : Key (admissible := admissible) (graph := graph) reference)
    (p : Part admissible i.1.val)
    (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ) :
    (properPartitionTerm reference different baseline i p).eval id (fun j => kappa j.val) =
      @ite ℝ (p.val ≠ {i.1.val}) (Classical.propDecidable _)
        (∏ piece : ↥p.val, (readBlock reference different kappa (pieceBlock p piece)
          (cornerValuation reference i.1.val i.2) + baseline (pieceBlock p piece))) 0 := by
  classical
  unfold properPartitionTerm
  split
  · rw [eval_prodExpr, Finset.prod_map_toList]
    apply Finset.prod_congr rfl
    intro piece _
    exact eval_smallerBlockTerm reference different baseline i _ _ kappa
  · rfl

/-- All correction terms are explicit polynomials in strictly smaller
blocks. The singleton offset of the top block is a constant. -/
noncomputable def correction (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ) :
    Corrections ℝ (rank (admissible := admissible) (graph := graph) reference) :=
  fun i => .add (.constant (baseline i.1))
    (sumExpr (Finset.univ : Finset (Part admissible i.1.val)).toList
      (properPartitionTerm reference different baseline i))

/-- The moment--cumulant partition formula has exactly the triangular
shape of the manuscript's joint-kernel corner coordinate map. -/
theorem rowMoment_eq_triangular (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (nonempty : ∀ B : Block admissible, B.val.Nonempty)
    (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ) :
    (fun i => rowMoment reference different baseline kappa i.1 (cornerValuation reference i.1.val i.2)) =
      forward id (rank reference) (correction reference different baseline) kappa := by
  classical
  funext i
  let x := cornerValuation reference i.1.val i.2
  let major := topPart i.1 (nonempty i.1)
  let term (p : Part admissible i.1.val) : ℝ :=
    ∏ piece : ↥p.val, (readBlock reference different kappa (pieceBlock p piece) x +
      baseline (pieceBlock p piece))
  have readMajor : readBlock reference different kappa i.1 x = kappa i :=
    block_right_inverse reference different i.1.val (fun a => kappa ⟨i.1, a⟩) i.2
  have hMajor : term major = kappa i + baseline i.1 := by
    let single : ↥major.val := ⟨i.1.val, Finset.mem_singleton_self _⟩
    have subsingle : (Finset.univ : Finset ↥major.val) = {single} := by
      ext b
      have equal : b = single := Subtype.ext (Finset.mem_singleton.mp b.property)
      simp [equal]
    unfold term
    rw [subsingle, Finset.prod_singleton]
    change readBlock reference different kappa i.1 x + baseline i.1 = _
    rw [readMajor]
  rw [forward_at]
  change (∑ p, term p) = kappa i +
    (correction reference different baseline i).eval id (fun j => kappa j.val)
  unfold correction
  rw [PolynomialExpr.eval, eval_sumExpr, Finset.sum_map_toList]
  simp only [PolynomialExpr.eval, id_eq, eval_properPartitionTerm]
  rw [← add_assoc, ← hMajor, ← Finset.add_sum_erase Finset.univ term (Finset.mem_univ major)]
  congr 1
  rw [← Finset.sum_subset (Finset.erase_subset major Finset.univ)
    (f := fun p => @ite ℝ (p.val ≠ {i.1.val}) (Classical.propDecidable _) (term p) 0)]
  · apply Finset.sum_congr rfl
    intro p hp
    have proper : p.val ≠ {i.1.val} := fun he => Finset.ne_of_mem_erase hp (Subtype.ext he)
    exact (ite_eq_left proper).symm
  · intro p _ notMember
    have hp : p = major := by
      by_contra distinct
      exact notMember (Finset.mem_erase.mpr ⟨distinct, Finset.mem_univ _⟩)
    simp [hp, major, topPart]

theorem readBlock_eq_full_cumulant (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (theta : Label admissible (Basis (graph := graph) reference) → ℝ)
    (B : Block admissible) (x : Valuation Value) :
    readBlock reference different (fun i => coordinateMap reference theta i.1 i.2) B x =
      blockMap reference B.val (fun j => theta ⟨B, j⟩) x := by
  let first := readBlock reference different (fun i => coordinateMap reference theta i.1 i.2) B
  let second := blockMap reference B.val (fun j => theta ⟨B, j⟩)
  have same : first = second := by
    apply corner_determines_grid reference B.val first second
    · exact blockMap_isContextual _ _ _
    · exact blockMap_isContextual _ _ _
    · exact blockMap_zeroOnSinks _ _ _
    · exact blockMap_zeroOnSinks _ _ _
    · intro corner
      exact block_right_inverse reference different B.val (coordinateMap reference theta B) corner
  exact congrFun same x

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)] in
def cornerCurrying (reference : Valuation Value) :
    ((B : Block admissible) → Corner (graph := graph) reference B.val → ℝ) ≃ₜ
      (Key (admissible := admissible) (graph := graph) reference → ℝ) where
  toFun := fun f i => f i.1 i.2
  invFun := fun f B a => f ⟨B, a⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_pi (fun i =>
    (continuous_apply i.2).comp (continuous_apply i.1))
  continuous_invFun := continuous_pi (fun B => continuous_pi (fun a =>
    continuous_apply (⟨B, a⟩ : Key (admissible := admissible) (graph := graph) reference)))

theorem rowMoment_isOpenMap (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (nonempty : ∀ B : Block admissible, B.val.Nonempty) :
    IsOpenMap (fun (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ)
      (i : Key (admissible := admissible) (graph := graph) reference) =>
      rowMoment reference different baseline kappa i.1 (cornerValuation reference i.1.val i.2)) := by
  have same : (fun (kappa : Key (admissible := admissible) (graph := graph) reference → ℝ)
      (i : Key (admissible := admissible) (graph := graph) reference) =>
      rowMoment reference different baseline kappa i.1 (cornerValuation reference i.1.val i.2)) =
      forward id (rank reference) (correction reference different baseline) :=
    funext (rowMoment_eq_triangular reference different baseline nonempty)
  rw [same]
  exact (homeomorph id (rank reference) (correction reference different baseline)).isOpenMap

/-- The polynomial joint-cell map from the full centered cumulant vector,
using the one-block row cumulant and all proper partition terms. -/
noncomputable def jointCoordinate (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (theta : Label admissible (Basis (graph := graph) reference) → ℝ)
    (i : Key (admissible := admissible) (graph := graph) reference) : ℝ :=
  rowMoment reference different baseline (fun j => coordinateMap reference theta j.1 j.2)
    i.1 (cornerValuation reference i.1.val i.2)

theorem jointCoordinate_partition_expansion (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (theta : Label admissible (Basis (graph := graph) reference) → ℝ)
    (i : Key (admissible := admissible) (graph := graph) reference) :
    jointCoordinate reference different baseline theta i =
      ∑ p : Part admissible i.1.val, ∏ piece : ↥p.val,
        (blockMap reference piece.val (fun j => theta ⟨pieceBlock p piece, j⟩)
          (cornerValuation reference i.1.val i.2) + baseline (pieceBlock p piece)) := by
  unfold jointCoordinate rowMoment
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.prod_congr rfl
  intro piece _
  rw [readBlock_eq_full_cumulant]

theorem jointCoordinate_isOpenMap (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (nonempty : ∀ B : Block admissible, B.val.Nonempty) :
    IsOpenMap (jointCoordinate (graph := graph) reference different baseline) := by
  intro source openSource
  have openControlled := coordinateMap_isOpenMap reference different source openSource
  have openCurried := (cornerCurrying reference).isOpenMap _ openControlled
  have openJoint := rowMoment_isOpenMap reference different baseline nonempty _ openCurried
  simp only [Set.image_image] at openJoint
  change IsOpen (jointCoordinate reference different baseline '' source) at openJoint
  exact openJoint

#print axioms rowMoment_eq_triangular
#print axioms readBlock_eq_full_cumulant
#print axioms rowMoment_isOpenMap
#print axioms jointCoordinate_partition_expansion
#print axioms jointCoordinate_isOpenMap

end CtfLean.ControlledTau
