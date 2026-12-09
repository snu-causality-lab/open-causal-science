module
public import OpenCausalScience.Papers.LauritzenEtAl1990.EvidenceSlice
public import OpenCausalScience.Papers.LauritzenEtAl1990.MoralFactorization

/-! # Rule 1 for a finite recursive product

The action DAG describes the postintervention distribution. Sum its
normalized node kernels over the unconditioned coordinates. The
nonancestors of the query sets can first be eliminated, and separation
in the remaining moral graph splits every factor across the evidence.
No separate ancestral tabulation or Markov premise is required.
Source: https://proceedings.mlr.press/r0/pearl95a/pearl95a.pdf#page=10
-/

namespace OpenCausalScience.Papers.Pearl1995.RuleOneKernels

open Moralization
open LauritzenEtAl1990 KernelElimination CoordinateSummation MoralFactorization
open FiniteKernelLaw EvidenceSlice
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {A : Type} {G : DAG n} {states : List A}

private theorem cross_product (a b c d : Rat) :
    (a * b) * (c * d) = (a * d) * (c * b) := by
  calc
    (a * b) * (c * d) = a * ((b * c) * d) := by rw [Rat.mul_assoc a b, Rat.mul_assoc b c]
    _ = a * (d * (c * b)) := by rw [Rat.mul_comm _ d, Rat.mul_comm b c]
    _ = (a * d) * (c * b) := by rw [Rat.mul_assoc]

theorem ratio_eq_of_cross_product {a b c d : Rat}
    (supported : b ≠ 0) (marginalSupported : d ≠ 0)
    (cross : a * d = c * b) : a / b = c / d := by
  have divided := congrArg (fun cell : Rat => cell / d / b) cross
  have commute : c * b / d = c / d * b := by
    simp only [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b]
  rw [Rat.mul_div_cancel marginalSupported, commute, Rat.mul_div_cancel supported] at divided
  exact divided

def ReadsOnly {B : Type} (coordinates : Fin n → Bool) (readout : State n A → B) : Prop :=
  ∀ a b, (∀ v, coordinates v = true → a v = b v) → readout a = readout b

def freeVertices (Q : Query G) : List (Fin n) :=
  (List.finRange n).filter fun v => !Q.condition.member v

noncomputable def included (Q : Query G) (v : Fin n) : Bool :=
  open Classical in decide (Q.relevant v)

theorem included_iff (Q : Query G) (v : Fin n) :
    included Q v = true ↔ Q.relevant v := by
  simp [included]

private theorem included_of_evidence {Q : Query G} {v : Fin n}
    (mem : Q.condition.member v = true) : included Q v = true :=
  (included_iff Q v).mpr ((Q.relevant_iff v).mpr ⟨v, .inr (.inr mem), .inl rfl⟩)

private theorem included_of_left {Q : Query G} {v : Fin n}
    (mem : Q.left v = true) : included Q v = true :=
  (included_iff Q v).mpr ((Q.relevant_iff v).mpr ⟨v, .inl mem, .inl rfl⟩)

private theorem included_of_right {Q : Query G} {v : Fin n}
    (mem : Q.right v = true) : included Q v = true :=
  (included_iff Q v).mpr ((Q.relevant_iff v).mpr ⟨v, .inr (.inl mem), .inl rfl⟩)

noncomputable def relevantVertices (Q : Query G) : List (Fin n) :=
  (List.finRange n).filter (included Q)

noncomputable def omittedVertices (Q : Query G) : List (Fin n) :=
  (List.finRange n).filter fun v => !included Q v

noncomputable def relevantFree (Q : Query G) : List (Fin n) :=
  (freeVertices Q).filter (included Q)

private theorem free_partition (Q : Query G) :
    (relevantFree Q ++ omittedVertices Q).Perm (freeVertices Q) := by
  have omittedEq : ((freeVertices Q).filter fun v => !included Q v) = omittedVertices Q := by
    unfold freeVertices omittedVertices
    rw [List.filter_filter]
    congr 1
    funext v
    cases h : Q.condition.member v
    · simp
    · simp [included_of_evidence h]
  rw [← omittedEq]
  exact List.filter_append_perm (included Q) (freeVertices Q)

def indicator {B : Type} (event : B → Bool) (x : B) : Rat :=
  if event x then 1 else 0

def kernelMass (Q : Query G) (K : Kernels G states) (w : State n A)
    (p q : State n A → Bool) : Rat :=
  sumCoordinates states (freeVertices Q) w
    (fun x => density K (List.finRange n) x * indicator (fun a => p a && q a) x)

private theorem kernelMass_eq_ancestral
    (Q : Query G) (K : Kernels G states) (w : State n A) (p q : State n A → Bool)
    (pReads : ReadsOnly Q.left p) (qReads : ReadsOnly Q.right q) :
    kernelMass Q K w p q = sumCoordinates states (relevantFree Q) w
      (fun x => density K (relevantVertices Q) x * indicator (fun a => p a && q a) x) := by
  let mask : State n A → Rat := indicator (fun a => p a && q a)
  have maskFixed (v : Fin n) (omitted : v ∈ omittedVertices Q) (x : State n A) (a : A) :
      mask (assign x v a) = mask x := by
    have notIncluded : included Q v = false :=
      Bool.not_eq_true' _ ▸ (List.mem_filter.mp omitted).2
    have left := pReads (assign x v a) x (by
      intro u inLeft
      have ne : u ≠ v := fun equal => by simpa [equal, notIncluded] using included_of_left inLeft
      simp [assign, ne])
    have right := qReads (assign x v a) x (by
      intro u inRight
      have ne : u ≠ v := fun equal => by simpa [equal, notIncluded] using included_of_right inRight
      simp [assign, ne])
    simp [mask, indicator, left, right]
  have reduce := AncestralElimination.marginalize_omitted K (List.finRange n) (included Q)
    (List.nodup_finRange n) (fun u v edge hv => (included_iff Q u).mpr
      (parent_is_relevant edge ((included_iff Q v).mp hv))) (omittedVertices Q) (List.Perm.refl _)
  calc
    _ = sumCoordinates states (relevantFree Q ++ omittedVertices Q) w
        (fun x => density K (List.finRange n) x * mask x) := by
      unfold kernelMass
      rw [sumCoordinates_eq_marginalize, sumCoordinates_eq_marginalize,
        marginalize_perm states _ (free_partition Q).symm]
    _ = _ := by
      rw [sumCoordinates_append]
      apply sumCoordinates_congr
      intro x _
      rw [sumCoordinates_eq_marginalize, marginalize_mul_fixed states _ mask _ maskFixed, reduce]
      rfl

noncomputable def leftMass (Q : Query G) (K : Kernels G states) (w : State n A)
    (p : State n A → Bool) : Rat :=
  sumCoordinates states ((relevantFree Q).filter (leftSide Q)) w
    (fun x => density K ((relevantVertices Q).filter (owner Q)) x * indicator p x)

noncomputable def rightMass (Q : Query G) (K : Kernels G states) (w : State n A)
    (q : State n A → Bool) : Rat :=
  sumCoordinates states ((relevantFree Q).filter fun v => !leftSide Q v) w
    (fun x => density K ((relevantVertices Q).filter fun v => !owner Q v) x * indicator q x)

theorem kernelMass_eq_product (Q : Query G) (K : Kernels G states) (w : State n A)
    (p q : State n A → Bool) (pReads : ReadsOnly Q.left p) (qReads : ReadsOnly Q.right q)
    (leftOutside : ∀ v, Q.left v = true → Q.condition.member v = false)
    (rightOutside : ∀ v, Q.right v = true → Q.condition.member v = false)
    (separated : ¬ Q.DConnection) :
    kernelMass Q K w p q = leftMass Q K w p * rightMass Q K w q := by
  obtain ⟨onLeft, onRight, factors⟩ :=
    separated_families_factorize Q K (relevantVertices Q)
      (fun v mem => (included_iff Q v).mp (List.mem_filter.mp mem).2)
      leftOutside rightOutside separated
  let ls := (relevantFree Q).filter (leftSide Q)
  let rs := (relevantFree Q).filter (fun v => !leftSide Q v)
  have split : (ls ++ rs).Perm (relevantFree Q) := List.filter_append_perm (leftSide Q) _
  have lc : ∀ v ∈ ls, leftSide Q v = true := fun v h => (List.mem_filter.mp h).2
  have rc : ∀ v ∈ rs, leftSide Q v = false := fun v h =>
    Bool.not_eq_true' _ ▸ (List.mem_filter.mp h).2
  let f := fun x => density K (relevantVertices Q) x * indicator (fun a => p a && q a) x
  let fL := fun x => density K ((relevantVertices Q).filter (owner Q)) x * indicator p x
  let fR := fun x => density K ((relevantVertices Q).filter fun v => !owner Q v) x * indicator q x
  have evidenceOutside (v : Fin n) (given : Q.condition.member v = true) :
      v ∉ relevantFree Q := by simp [relevantFree, freeVertices, given]
  have splitEvent (l r : State n A)
      (leftAgrees : ∀ v, v ∉ ls → l v = w v) (rightAgrees : ∀ v, v ∉ rs → r v = w v) :
      f (splice (leftSide Q) l r) = fL l * fR r := by
    have same : ∀ v, Q.condition.member v = true → l v = r v := by
      intro v given
      exact (leftAgrees v (fun h => evidenceOutside v given (List.mem_filter.mp h).1)).trans
        (rightAgrees v (fun h => evidenceOutside v given (List.mem_filter.mp h).1)).symm
    have first := pReads (splice (leftSide Q) l r) l
      (fun v hv => by simp [splice, onLeft v hv])
    have second := qReads (splice (leftSide Q) l r) r
      (fun v hv => by simp [splice, onRight v hv])
    dsimp only [f, fL, fR, indicator]
    simp only [factors l r same, first, second]
    cases p l <;> cases q r <;> simp [Rat.mul_one, Rat.mul_zero, Rat.zero_mul]
  rw [kernelMass_eq_ancestral Q K w p q pReads qReads]
  change sumCoordinates states (relevantFree Q) w f = _
  calc
    _ = sumCoordinates states (ls ++ rs) w f := by
      rw [sumCoordinates_eq_marginalize, sumCoordinates_eq_marginalize,
        marginalize_perm states f split]
    _ = sumCoordinates states ls w
        (fun l => sumCoordinates states rs w (fun r => f (splice (leftSide Q) l r))) :=
      sumCoordinates_split states ls rs w f (leftSide Q) lc rc
    _ = sumCoordinates states ls w (fun l => sumCoordinates states rs w (fun r => fL l * fR r)) := by
      apply sumCoordinates_congr
      intro l leftAgrees
      apply sumCoordinates_congr
      intro r rightAgrees
      exact splitEvent l r leftAgrees rightAgrees
    _ = _ := by
      have scalar (coords : List (Fin n)) (x : State n A) (c : Rat) (term : State n A → Rat) :
          sumCoordinates states coords x (fun y => c * term y) =
            c * sumCoordinates states coords x term := by
        induction coords generalizing x with
        | nil => rfl
        | cons v vs ih =>
          simp only [sumCoordinates, ih, sum_mul_left]
      calc
        _ = sumCoordinates states ls w (fun l => fL l * sumCoordinates states rs w fR) :=
          sumCoordinates_congr states ls w _ _ (fun l _ => scalar rs w (fL l) fR)
        _ = _ := by
          simp only [Rat.mul_comm _ (sumCoordinates states rs w fR), scalar]
          change _ = sumCoordinates states ls w fL * sumCoordinates states rs w fR
          rw [Rat.mul_comm]

theorem kernelCrossProduct (Q : Query G) (K : Kernels G states) (w : State n A)
    (p q : State n A → Bool) (pReads : ReadsOnly Q.left p) (qReads : ReadsOnly Q.right q)
    (leftOutside : ∀ v, Q.left v = true → Q.condition.member v = false)
    (rightOutside : ∀ v, Q.right v = true → Q.condition.member v = false)
    (separated : ¬ Q.DConnection) :
    kernelMass Q K w p q * kernelMass Q K w (fun _ => true) (fun _ => true) =
      kernelMass Q K w p (fun _ => true) * kernelMass Q K w (fun _ => true) q := by
  have leftTrue : ReadsOnly (A := A) Q.left (fun _ => true) := fun _ _ _ => rfl
  have rightTrue : ReadsOnly (A := A) Q.right (fun _ => true) := fun _ _ _ => rfl
  rw [kernelMass_eq_product Q K w p q pReads qReads leftOutside rightOutside separated,
    kernelMass_eq_product Q K w _ _ leftTrue rightTrue leftOutside rightOutside separated,
    kernelMass_eq_product Q K w p _ pReads rightTrue leftOutside rightOutside separated,
    kernelMass_eq_product Q K w _ q leftTrue qReads leftOutside rightOutside separated]
  exact cross_product _ _ _ _

theorem supported_observation_deletion_for_kernels
    (Q : Query G) (K : Kernels G states) (w : State n A)
    (p q : State n A → Bool) (pReads : ReadsOnly Q.left p) (qReads : ReadsOnly Q.right q)
    (leftOutside : ∀ v, Q.left v = true → Q.condition.member v = false)
    (rightOutside : ∀ v, Q.right v = true → Q.condition.member v = false)
    (separated : ¬ Q.DConnection)
    (supported : kernelMass Q K w (fun _ => true) q ≠ 0)
    (marginalSupported : kernelMass Q K w (fun _ => true) (fun _ => true) ≠ 0) :
    kernelMass Q K w p q / kernelMass Q K w (fun _ => true) q =
      kernelMass Q K w p (fun _ => true) / kernelMass Q K w (fun _ => true) (fun _ => true) :=
  ratio_eq_of_cross_product supported marginalSupported
    (kernelCrossProduct Q K w p q pReads qReads leftOutside rightOutside separated)

def evidenceEvent [DecidableEq A] (Q : Query G) (w : State n A) : State n A → Bool :=
  agreesOn ((List.finRange n).filter Q.condition.member) w

theorem evidenceEvent_eq_true [DecidableEq A] {Q : Query G} {w x : State n A} :
    evidenceEvent Q w x = true ↔ ∀ v, Q.condition.member v = true → x v = w v := by
  simp [evidenceEvent, agreesOn_eq_true]

theorem kernelLaw_mass_eq_kernelMass [DecidableEq A]
    (Q : Query G) (K : Kernels G states) (fixed w : State n A)
    (nonnegative : ∀ v x, 0 ≤ K.value v x) (unique : states.Nodup)
    (validWeight : ∀ v, Q.condition.member v = true → w v ∈ states) (p q : State n A → Bool) :
    (kernelLaw K fixed nonnegative).mass (fun x => evidenceEvent Q w x && (p x && q x)) =
      kernelMass Q K w p q := by
  unfold evidenceEvent
  rw [kernel_mass_eq_slice K fixed w nonnegative Q.condition.member (fun x => p x && q x)
    unique validWeight]
  unfold kernelMass
  apply sumCoordinates_congr
  intro a _
  cases h : p a && q a <;> simp [indicator, h, Rat.mul_zero, Rat.mul_one]

theorem kernelLaw_independent_at [DecidableEq A] {Y S : Type}
    (Q : Query G) (K : Kernels G states) (fixed w : State n A)
    (nonnegative : ∀ v x, 0 ≤ K.value v x) (unique : states.Nodup)
    (validWeight : ∀ v, Q.condition.member v = true → w v ∈ states)
    (leftReadout : State n A → Y) (rightReadout : State n A → S)
    (leftReads : ReadsOnly Q.left leftReadout) (rightReads : ReadsOnly Q.right rightReadout)
    (leftOutside : ∀ v, Q.left v = true → Q.condition.member v = false)
    (rightOutside : ∀ v, Q.right v = true → Q.condition.member v = false)
    (separated : ¬ Q.DConnection) :
    (kernelLaw K fixed nonnegative).IndependentAt leftReadout rightReadout (evidenceEvent Q w) := by
  intro p q
  let p' := p ∘ leftReadout
  let q' := q ∘ rightReadout
  let law := kernelLaw K fixed nonnegative
  let evidence := evidenceEvent Q w
  have compare := kernelLaw_mass_eq_kernelMass Q K fixed w nonnegative unique validWeight
  have both := compare p' q'
  have none := compare (fun _ => true) (fun _ => true)
  have first := compare p' (fun _ => true)
  have second := compare (fun _ => true) q'
  simp only [Bool.and_true, Bool.true_and] at none first second
  change law.mass (fun a => evidence a && (p' a && q' a)) * law.mass evidence =
    law.mass (fun a => evidence a && p' a) * law.mass (fun a => evidence a && q' a)
  rw [both, none, first, second]
  exact kernelCrossProduct Q K w p' q'
    (fun _ _ h => congrArg p (leftReads _ _ h)) (fun _ _ h => congrArg q (rightReads _ _ h))
    leftOutside rightOutside separated

end

end OpenCausalScience.Papers.Pearl1995.RuleOneKernels
