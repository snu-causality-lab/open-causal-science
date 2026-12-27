module
public import OpenCausalScience.Probability.FiniteMass
public import OpenCausalScience.Papers.RichardsonEtAl2023.Fixing

/-! # Order invariance of quotient fixing

Richardson, Evans, Robins and Shpitser (2023), Definition 19,
Lemma 30, Theorem 31, and Appendix A.7. A step divides the kernel
by its fixing conditional. The pair laws specify the divisor
identities used by the two cases of Lemma 30. The first case uses
both factorizations of a common joint conditional. The second says
that each divisor is unaffected by fixing the other vertex.

The proof separates those local conditional identities from the
adjacent-swap argument. The derivation of the local identities
from the nested Markov property remains a separate obligation.
Source: https://arxiv.org/pdf/1701.06686v6#page=50
-/

namespace OpenCausalScience.Papers.RichardsonEtAl2023.KernelFixing

@[expose] public section

/-- The two cases of Appendix A.7, evaluated at one assignment.
The four entries are the divisors for fixing `r`, `s` after `r`,
`s`, and `r` after `s`, respectively. -/
inductive PairDivisors : Rat → Rat → Rat → Rat → Prop
  | sameDistrict (both left right context : Rat) (leftSupport : left ≠ 0)
      (rightSupport : right ≠ 0) :
      PairDivisors (both / right) (right / context) (both / left) (left / context)
  | differentDistrict (r s : Rat) : PairDivisors r s s r

theorem PairDivisors.product_eq {r rs s sr : Rat} (law : PairDivisors r rs s sr) :
    r * rs = s * sr := by
  cases law with
  | sameDistrict both left right context leftSupport rightSupport =>
    simp only [Rat.div_def right context, Rat.div_def left context, ← Rat.mul_assoc]
    rw [Rat.div_mul_cancel rightSupport, Rat.div_mul_cancel leftSupport]
  | differentDistrict => exact Rat.mul_comm _ _

private theorem divide_twice (a b c : Rat) : a / b / c = a / (b * c) := by
  rw [Rat.div_def (a / b) c, Rat.div_def a b, Rat.div_def a (b * c), Rat.inv_mul_rev,
    Rat.mul_assoc, Rat.mul_comm b⁻¹ c⁻¹]

/-- This is the cellwise calculation in Lemma 30 once its conditional
identities hold. The support of all divisors is checked separately. -/
theorem PairDivisors.quotient_eq {r rs s sr : Rat} (law : PairDivisors r rs s sr)
    (cell : Rat) : cell / r / rs = cell / s / sr := by
  rw [divide_twice, divide_twice, law.product_eq]

variable {V A : Type} [DecidableEq V]

abbrev Kernel (A : Type) := A → Rat

section FiniteTables

open Probability.FiniteMass

variable {n : Nat} {X : Fin n → Type} [∀ v, DecidableEq (X v)]

abbrev Assignment (X : Fin n → Type) := ∀ v, X v

def agreesOn (keep : Fin n → Bool) (value candidate : Assignment X) : Bool :=
  (List.finRange n).all fun v => !keep v || decide (candidate v = value v)

/-- Conditional probability at an assignment. The caller's context
includes the fixed inputs, which are therefore held fixed by the sum. -/
def fixingConditional (cells : List (Assignment X)) (q : Kernel (Assignment X))
    (context : Fin n → Bool) (r : Fin n) (value : Assignment X) : Rat :=
  mass cells q (agreesOn (fun v => (v == r) || context v) value) /
    mass cells q (agreesOn context value)

private theorem mass_nonnegative (cells : List A) (q : Kernel A) (event : A → Bool)
    (nonnegative : ∀ a ∈ cells, 0 ≤ q a) : 0 ≤ mass cells q event := by
  induction cells with
  | nil => exact Std.le_refl 0
  | cons head tail ih =>
    have headNonnegative : 0 ≤ q head := nonnegative head List.mem_cons_self
    have tailNonnegative := ih (fun a h => nonnegative a (List.mem_cons_of_mem _ h))
    change 0 ≤ (if event head then q head else 0) + mass tail q event
    cases event head <;> simp only [Bool.false_eq_true, ite_false, ite_true, Rat.zero_add]
    · exact tailNonnegative
    · exact Rat.add_nonneg headNonnegative tailNonnegative

private theorem mass_positive_of_member {cells : List A} {q : Kernel A} {event : A → Bool}
    {a : A} (member : a ∈ cells) (selected : event a = true)
    (positive : ∀ c ∈ cells, 0 < q c) : 0 < mass cells q event := by
  induction cells with
  | nil => simp at member
  | cons head tail ih =>
    have headPositive : 0 < q head := positive head List.mem_cons_self
    have tailPositive : ∀ c ∈ tail, 0 < q c :=
      fun c h => positive c (List.mem_cons_of_mem _ h)
    have tailNonnegative := mass_nonnegative tail q event (fun c h =>
      Rat.le_of_lt (tailPositive c h))
    change 0 < (if event head then q head else 0) + mass tail q event
    rcases List.mem_cons.mp member with same | remaining
    · subst head
      simp only [selected, ite_true]
      have lt : 0 + mass tail q event < q a + mass tail q event :=
        Rat.add_lt_add_right.mpr headPositive
      have le : 0 ≤ 0 + mass tail q event := by simpa only [Rat.zero_add] using tailNonnegative
      exact Std.lt_of_le_of_lt le lt
    · have pos := ih remaining tailPositive
      cases event head
      · simpa only [Bool.false_eq_true, ite_false, Rat.zero_add] using pos
      · simp only [ite_true]
        have lt : 0 + mass tail q event < q head + mass tail q event :=
          Rat.add_lt_add_right.mpr headPositive
        have le : 0 ≤ 0 + mass tail q event := by
          simpa only [Rat.zero_add] using Rat.le_of_lt pos
        exact Std.lt_of_le_of_lt le lt

/-- A strictly positive table and its listed assignment give
positive support to both marginals used by the fixing conditional. -/
theorem fixing_conditional_positive (cells : List (Assignment X))
    (q : Kernel (Assignment X)) (positive : ∀ a ∈ cells, 0 < q a)
    (context : Fin n → Bool) (r : Fin n) {value : Assignment X}
    (member : value ∈ cells) : 0 < fixingConditional cells q context r value := by
  have selected (keep : Fin n → Bool) : agreesOn keep value value = true := by
    simp [agreesOn, List.all_eq_true]
  unfold fixingConditional
  rw [Rat.div_def]
  exact Rat.mul_pos (mass_positive_of_member member (selected _) positive)
    (Rat.inv_pos.mpr (mass_positive_of_member member (selected _) positive))

end FiniteTables

def remove (current : List V) (vertex : V) : List V :=
  current.filter (· != vertex)

theorem remove_comm (current : List V) (v w : V) :
    remove (remove current v) w = remove (remove current w) v := by
  simp [remove, List.filter_filter, Bool.and_comm]

inductive ValidOrder (fixable : List V → V → Prop) : List V → List V → Prop
  | nil (current) : ValidOrder fixable current []
  | cons {current rest vertex} :
      fixable current vertex → ValidOrder fixable (remove current vertex) rest →
      ValidOrder fixable current (vertex :: rest)

/-- A fixing divisor is evaluated in the current kernel and current
random set. The assignment includes both random and fixed coordinates. -/
abbrev Divisor (V A : Type) := List V → Kernel A → V → A → Rat

def fix (divisor : Divisor V A) (current : List V) (kernel : Kernel A)
    (vertex : V) : Kernel A :=
  fun a => kernel a / divisor current kernel vertex a

def fixOrder (divisor : Divisor V A) (current : List V) (kernel : Kernel A) :
    List V → Kernel A
  | [] => kernel
  | vertex :: rest => fixOrder divisor (remove current vertex)
      (fix divisor current kernel vertex) rest

/-- Membership and persistence are the graph hypotheses. `markov`
records the available conditions on reached kernels, independently
of the order theorem. `pair` records the conditional identities of
Lemma 30 for any pair of simultaneously fixable vertices. -/
structure FixingLaws (fixable : List V → V → Prop) (divisor : Divisor V A)
    (markov : List V → Kernel A → Prop) : Prop where
  present : ∀ {current v}, fixable current v → v ∈ current
  persists : ∀ {current v w}, v ≠ w → fixable current v →
    fixable (remove current w) v
  step : ∀ {current q v}, markov current q → fixable current v →
    markov (remove current v) (fix divisor current q v)
  pair : ∀ {current q v w}, markov current q → v ≠ w →
    fixable current v → fixable current w → ∀ a,
    PairDivisors
      (divisor current q v a)
      (divisor (remove current v) (fix divisor current q v) w a)
      (divisor current q w a)
      (divisor (remove current w) (fix divisor current q w) v a)

variable {fixable : List V → V → Prop} {divisor : Divisor V A}
  {markov : List V → Kernel A → Prop}

/-- Step sequence choices arise from the random set. A vertex cannot
be fixed twice, even when the random list is not duplicate-free. -/
theorem ValidOrder.nodup (present : ∀ {current v}, fixable current v → v ∈ current)
    {current order} (valid : ValidOrder fixable current order) : order.Nodup := by
  have inside {c o} (h : ValidOrder fixable c o) : o ⊆ c := by
    induction h with
    | nil => simp
    | @cons c rest v fv later ih =>
      intro w hw
      rcases List.mem_cons.mp hw with he | hr
      · exact he ▸ present fv
      · exact (List.mem_filter.mp (ih hr)).1
  induction valid with
  | nil => simp
  | @cons c rest v fv later ih =>
    refine List.nodup_cons.mpr ⟨fun h => ?_, ih⟩
    simpa [remove] using (inside later h)

theorem fix_comm (laws : FixingLaws fixable divisor markov) {current q v w}
    (hm : markov current q) (different : v ≠ w)
    (hv : fixable current v) (hw : fixable current w) :
    fix divisor (remove current v) (fix divisor current q v) w =
      fix divisor (remove current w) (fix divisor current q w) v := by
  funext a
  exact (laws.pair hm different hv hw a).quotient_eq (q a)

private theorem move_to_front (laws : FixingLaws fixable divisor markov)
    {current order v} (valid : ValidOrder fixable current order)
    (member : v ∈ order) (hv : fixable current v) {q} (hm : markov current q) :
    ValidOrder fixable (remove current v) (order.erase v) ∧
      fixOrder divisor current q order =
        fixOrder divisor (remove current v) (fix divisor current q v) (order.erase v) := by
  induction valid generalizing q with
  | nil => simp at member
  | @cons c rest w hw later ih =>
    by_cases equal : w = v
    · subst w
      simp only [List.erase_cons_head, fixOrder, and_true]
      exact later
    · have tailMember := (List.mem_cons.mp member).resolve_left (Ne.symm equal)
      obtain ⟨tailValid, tailKernel⟩ :=
        ih tailMember (laws.persists (Ne.symm equal) hv) (laws.step hm hw)
      rw [List.erase_cons_tail (fun h => equal (beq_iff_eq.mp h))]
      constructor
      · apply ValidOrder.cons (laws.persists equal hw)
        rwa [remove_comm c v w]
      · simp only [fixOrder]
        rw [tailKernel, remove_comm c v w, ← fix_comm laws hm (Ne.symm equal) hv hw]

private theorem order_eq_of_perm (laws : FixingLaws fixable divisor markov)
    {current first second} (valid : ValidOrder fixable current first)
    (other : ValidOrder fixable current second) (same : first.Perm second)
    {q} (hm : markov current q) :
    fixOrder divisor current q first = fixOrder divisor current q second := by
  induction valid generalizing q second with
  | nil => simp_all
  | @cons c rest v hv later ih =>
    have member := same.mem_iff.mp (List.mem_cons_self (a := v) (l := rest))
    obtain ⟨tailValid, value⟩ := move_to_front laws other member hv hm
    have tails : rest.Perm (second.erase v) :=
      (same.trans (List.perm_cons_erase member)).cons_inv
    exact (ih tailValid tails (laws.step hm hv)).trans value.symm

/-- Theorem 31's order argument for the kernel. Under the local
divisor laws at reached states, valid fixing sequences with the
same vertex set give equal kernels. -/
theorem same_kernel_after_fixing_same_set (laws : FixingLaws fixable divisor markov)
    {current first second} (valid : ValidOrder fixable current first)
    (other : ValidOrder fixable current second) (same : ∀ v, v ∈ first ↔ v ∈ second)
    {q} (hm : markov current q) :
    fixOrder divisor current q first = fixOrder divisor current q second :=
  order_eq_of_perm laws valid other
    ((List.perm_ext_iff_of_nodup (valid.nodup laws.present) (other.nodup laws.present)).mpr
      same) hm

section CADMG

open TianPearl2003.IdentifyRecurrence Shpitser2023.FixedPointObstruction

variable {n : Nat} {X : Fin n → Type} [∀ v, DecidableEq (X v)]

/-- The denominator uses the other random district members and its
random parents. All fixed coordinates are held fixed. Under the
paper's Markov premise the fixed coordinates outside the blanket
can be suppressed. -/
def cadmgDivisor (graph : MixedGraph n) (cells : List (Assignment X)) :
    Divisor (Fin n) (Assignment X) :=
  fun current q r value =>
    let component := district graph current r
    let context := fun v =>
      !current.contains v ||
        ((v != r) && (component.contains v ||
          component.any (fun w => graph.edge v false w true)))
    fixingConditional cells q context r value

theorem cadmg_fix_preserves_positive_cells (graph : MixedGraph n)
    (cells : List (Assignment X)) (current : List (Fin n)) (q : Kernel (Assignment X))
    (positive : ∀ a ∈ cells, 0 < q a) (r : Fin n) :
    ∀ a ∈ cells, 0 < fix (cadmgDivisor graph cells) current q r a := by
  intro a member
  have support : 0 < cadmgDivisor graph cells current q r a :=
    fixing_conditional_positive cells q positive _ r member
  rw [fix, Rat.div_def]
  exact Rat.mul_pos (positive a member) (Rat.inv_pos.mpr support)

/-- The kernel argument instantiated with current-set CADMG fixability
and the finite table divisor. The two conditional identities are
required at kernels reached by valid fixing steps. -/
theorem cadmg_kernel_order_invariant
    (graph : MixedGraph n) (cells : List (Assignment X))
    (markov : List (Fin n) → Kernel (Assignment X) → Prop)
    (preserved : ∀ {current q v}, markov current q → Fixable graph current v →
      markov (remove current v) (fix (cadmgDivisor graph cells) current q v))
    (localDivisors : ∀ {current q v w}, markov current q → v ≠ w →
      Fixable graph current v → Fixable graph current w → ∀ a,
        let d := cadmgDivisor graph cells
        PairDivisors
          (d current q v a)
          (d (remove current v) (fix d current q v) w a)
          (d current q w a)
          (d (remove current w) (fix d current q w) v a))
    {current first second} (valid : ValidOrder (Fixable graph) current first)
    (other : ValidOrder (Fixable graph) current second)
    (same : ∀ v, v ∈ first ↔ v ∈ second) {q} (hm : markov current q) :
    fixOrder (cadmgDivisor graph cells) current q first =
      fixOrder (cadmgDivisor graph cells) current q second := by
  apply same_kernel_after_fixing_same_set (markov := markov) ?_ valid other same hm
  exact ⟨fun h => h.1, Fixing.fixable_after_removing_random, preserved, localDivisors⟩

end CADMG

end

end OpenCausalScience.Papers.RichardsonEtAl2023.KernelFixing
