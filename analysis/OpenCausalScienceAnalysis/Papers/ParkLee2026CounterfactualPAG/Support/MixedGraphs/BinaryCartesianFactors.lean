import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BinaryFactorSupport
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CartesianResponseFactors

/-! A binary polynomial factorization yields a two-block Cartesian
partition of the retained response coordinates. -/

namespace CtfLean.BinaryCartesianFactors

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap
open ResponseEventPolynomials RestrictedResponseEventPolynomials
open BinaryFactorSupport CartesianResponseFactors
open scoped BigOperators

variable {V : Type} [DecidableEq V] [Fintype V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (reference : Valuation Value) (bidirected : V → V → Prop)

local notation "Coordinate" => Label (Connected bidirected) (Basis (graph := graph) reference)
local notation "Polynomial" => MvPolynomial Coordinate ℝ

theorem cartesian_projection_of_binary_factorization
    (event : ResponseState Value graph → Prop)
    {active : Finset V} (left right : Finset V) (apart : Disjoint left right)
    (cover : left ∪ right = active) (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty)
    (p q : Polynomial)
    (leftLocal : ∀ label ∈ p.vars, vertices label ⊆ left)
    (rightLocal : ∀ label ∈ q.vars, vertices label ⊆ right)
    (factors : eventPolynomial reference bidirected event = p * q) :
    CartesianPartitions.Cartesian (fun row : ResponseSubtuple Value graph active =>
      ∃ full : ResponseState Value graph, event full ∧ restrictTables active full = row)
      (binaryPartition left right apart cover leftNonempty rightNonempty) := by
  let partition := binaryPartition left right apart cover leftNonempty rightNonempty
  have different : left ≠ right := binaryPartition_left_ne_right apart leftNonempty
  let factor (block : Finset V) : Polynomial := if block = left then p else q
  have atLeft : factor left = p := ite_eq_left rfl
  have atRight : factor right = q := ite_eq_right different.symm
  have locality (i : ↥partition.parts) :
      ∀ label ∈ (factor i.val).vars, vertices label ⊆ i.val := by
    have inBlocks : i.val = left ∨ i.val = right := by
      simpa only [partition, binaryPartition_parts, Finset.mem_insert, Finset.mem_singleton] using i.property
    rcases inBlocks with h | h
    · simpa only [h, atLeft] using leftLocal
    · simpa only [h, atRight] using rightLocal
  have product :
      eventPolynomial reference bidirected event = ∏ i : ↥partition.parts, factor i.val := by
    change eventPolynomial reference bidirected event =
      ∏ i ∈ partition.parts.attach, factor i.val
    rw [Finset.prod_attach, show partition.parts = {left, right} from rfl,
      Finset.prod_insert (show left ∉ ({right} : Finset (Finset V)) from
        fun mem => different (Finset.mem_singleton.mp mem)), Finset.prod_singleton, atLeft, atRight]
    exact factors
  exact cartesian_projection_of_factorization reference bidirected event partition
    (fun i => factor i.val) locality product

#print axioms cartesian_projection_of_binary_factorization

end CtfLean.BinaryCartesianFactors
