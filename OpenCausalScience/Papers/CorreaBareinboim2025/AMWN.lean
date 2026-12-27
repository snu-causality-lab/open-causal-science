module
public import OpenCausalScience.Probability.FiniteMass
public import OpenCausalScience.Graph.MSeparation

/-! # Ancestral multi-world networks

Algorithm 1 uses shared private roots for copies of the same vertex
and shared pair roots for copies of bidirected neighbors. In a model
whose independent exogenous roots have clique children, each real
root fork survives this replacement. The binary example illustrates
the distinction between separation and cellwise independence.
Source: https://causalai.net/r115.pdf (July 2025, Section 2.3)
-/

namespace OpenCausalScience.Papers.CorreaBareinboim2025.AMWN

open Probability.FiniteMass (mass mass_congr_on_support)

@[expose] public section

inductive Root (V : Type)
  | privateRoot (vertex : V)
  | sharedRoot (first second : V)

def Root.child {V : Type} : Root V → V → Prop
  | .privateRoot vertex, v => v = vertex
  | .sharedRoot first second, v => v = first ∨ v = second

def Root.allowed {V : Type} (bidirected : V → V → Prop) : Root V → Prop
  | .privateRoot _ => True
  | .sharedRoot first second => bidirected first second

theorem root_fork_preserved {R V T : Type} (vertex : T → V)
    (children : R → V → Prop) (bidirected : V → V → Prop)
    (clique : ∀ root u v, children root u → children root v → u ≠ v → bidirected u v)
    (root : R) (left right : T)
    (leftChild : children root (vertex left)) (rightChild : children root (vertex right)) :
    ∃ replacement : Root V, replacement.allowed bidirected ∧
      replacement.child (vertex left) ∧ replacement.child (vertex right) := by
  classical
  by_cases equal : vertex left = vertex right
  · exact ⟨.privateRoot (vertex left), trivial, rfl, equal.symm⟩
  · exact ⟨.sharedRoot (vertex left) (vertex right),
      clique root _ _ leftChild rightChild equal, .inl rfl, .inr rfl⟩

def independentCell {Ω : Type} (atoms : List Ω) (weight : Ω → Rat)
    (left right evidence : Ω → Bool) : Prop :=
  mass atoms weight (fun u => (left u && right u) && evidence u) * mass atoms weight evidence =
    mass atoms weight (fun u => left u && evidence u) *
      mass atoms weight (fun u => right u && evidence u)

theorem independent_cell_symm {Ω : Type} (atoms : List Ω) (weight : Ω → Rat)
    (left right evidence : Ω → Bool) :
    independentCell atoms weight left right evidence ↔
      independentCell atoms weight right left evidence := by
  unfold independentCell
  rw [Rat.mul_comm (mass atoms weight (fun u => left u && evidence u))]
  simp only [Bool.and_comm (left _) (right _)]

theorem independent_cell_of_constant {Ω : Type} (atoms : List Ω) (weight : Ω → Rat)
    (left right evidence : Ω → Bool) (value : Bool)
    (constant : ∀ u, evidence u = true → left u = value) :
    independentCell atoms weight left right evidence := by
  have leftMass : mass atoms weight (fun u => left u && evidence u) =
      mass atoms weight (fun u => value && evidence u) := by
    apply mass_congr_on_support
    intro unit _ _
    cases cell : evidence unit <;> simp [constant unit, cell]
  have jointMass : mass atoms weight (fun u => (left u && right u) && evidence u) =
      mass atoms weight (fun u => (value && right u) && evidence u) := by
    apply mass_congr_on_support
    intro unit _ _
    cases cell : evidence unit <;> simp [constant unit, cell]
  unfold independentCell
  rw [leftMass, jointMass]
  cases value
  · have zero (samples : List Ω) : (samples.map (fun _ => (0 : Rat))).sum = 0 := by
      induction samples with
      | nil => rfl
      | cons atom rest ih => simp [ih, Rat.zero_add]
    simp [mass, zero atoms, Rat.zero_mul]
  · simp only [Bool.true_and, Rat.mul_comm]

/-- In each observed binary cell, consistency fixes one of the two
potential outcomes. The corresponding conditional independence holds
at every supported cell, regardless of the dependence between the
two responses before conditioning. -/
theorem binary_response_independence {Ω : Type} (atoms : List Ω) (weight : Ω → Rat)
    (x y zeroResponse oneResponse : Ω → Bool)
    (consistent : ∀ u, y u = if x u then oneResponse u else zeroResponse u)
    (treatment outcome leftValue rightValue : Bool) :
    independentCell atoms weight (fun u => zeroResponse u == leftValue)
      (fun u => oneResponse u == rightValue)
      (fun u => (x u == treatment) && (y u == outcome)) := by
  cases treatment
  · apply independent_cell_of_constant _ _ _ _ _ (outcome == leftValue)
    intro u evidence
    simp only [Bool.and_eq_true, beq_iff_eq] at evidence
    have yEq : y u = zeroResponse u := by simpa [evidence.1] using consistent u
    rw [← yEq, evidence.2]
  · apply (independent_cell_symm _ _ _ _ _).mpr
    apply independent_cell_of_constant _ _ _ _ _ (outcome == rightValue)
    intro u evidence
    simp only [Bool.and_eq_true, beq_iff_eq] at evidence
    have yEq : y u = oneResponse u := by simpa [evidence.1] using consistent u
    rw [← yEq, evidence.2]

def binaryNetwork : MarkedGraph 6 := .ofAscending fun u v =>
  match u.val, v.val with
  | 0, 2 | 0, 3 | 0, 5 | 1, 4 | 4, 5 => some (false, true)
  | _, _ => none

/-- The fork through the private root of Y stays open given observed X and Y. -/
theorem binary_example_d_connected :
    binaryNetwork.MConnected 2 3 (BitVec.ofNat 6 48) :=
  ⟨[2, 0, 3], by decide, rfl, rfl, by decide⟩

end
end OpenCausalScience.Papers.CorreaBareinboim2025.AMWN
