module
public import OpenCausalScience.Papers.NabiEtAl2020.PatternFactorization

/-! Full-law recovery under itemwise conditionally independent
nonresponse, Sadinle and Reiter (2017), Theorem 1. Dependent coordinate
types represent Cartesian support, with each type containing only
the substantive values supported in the stratum. -/

namespace OpenCausalScience.Papers.NabiEtAl2020.ICIN

open Probability.FiniteSummation
open PatternFactorization

@[expose] public section

variable {I P : Type}

/-- Removing a missing coordinate partitions the proper subpatterns into
those that omit that coordinate and those that contain it. -/
structure ResponseMasks (I P : Type) extends Patterns P where
  missing : P → I → Bool
  erase : P → I → P
  without : ∀ s i, missing s i = true →
    ((proper s).filter (fun t => !(missing t i))).Perm (erase s i :: proper (erase s i))

/-- Enumerate the proper subpatterns of an ordered missing set. -/
def properLists {T : Type} : List T → List (List T)
  | [] => []
  | i :: rest => (properLists rest).map (i :: ·) ++ (rest :: properLists rest)

theorem properLists_shorter {T : Type} (xs ys : List T) (mem : ys ∈ properLists xs) :
    ys.length < xs.length := by
  induction xs generalizing ys with
  | nil => simp [properLists] at mem
  | cons i rest ih =>
    simp only [properLists, List.mem_append, List.mem_map, List.mem_cons] at mem
    rcases mem with ⟨z, hz, rfl⟩ | rfl | hz
    · exact Nat.succ_lt_succ (ih z hz)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (ih ys hz) (Nat.lt_succ_self _)

def excludes [DecidableEq I] (i : I) (s : List I) : Bool := !(decide (i ∈ s))

theorem filter_all_without [DecidableEq I] (i : I) (s : List I) :
    (s :: properLists s).filter (excludes i) =
      (s.filter (· != i)) :: properLists (s.filter (· != i)) := by
  induction s with
  | nil => simp [properLists, excludes]
  | cons j rest ih =>
    change (((rest :: properLists rest).map (j :: ·)) ++ (rest :: properLists rest)).filter _ = _
    rw [List.filter_append, List.filter_map]
    by_cases eq : j = i
    · subst j
      have omitted : (excludes i ∘ fun t => i :: t) = fun _ => false := by
        funext t
        simp [excludes]
      rw [omitted, ih]
      simp
    · have same : (excludes i ∘ fun t => j :: t) = excludes i := by
        funext t
        simp [excludes, List.mem_cons, Ne.symm eq]
      rw [same, ih]
      have kept := bne_iff_ne.mpr eq
      simp only [List.filter_cons, kept]
      rfl

def listResponseMasks [DecidableEq I] : ResponseMasks I (List I) where
  rank := List.length
  proper := properLists
  smaller := fun {s t} h => properLists_shorter s t h
  missing := fun s i => decide (i ∈ s)
  erase := fun s i => s.filter (· != i)
  without := by
    intro s i missing
    have eq := filter_all_without i s
    have present : excludes i s = false := by
      change decide (i ∈ s) = true at missing
      simp [excludes, missing]
    rw [List.filter_cons, present] at eq
    change ((properLists s).filter (excludes i)).Perm _
    rw [← eq]
    exact List.Perm.refl _

private theorem product_attach {T : Type} (xs : List T) (f : T → Rat) :
    productOver xs.attach (fun t => f t.val) = productOver xs f := by
  unfold productOver
  exact List.foldr_attach (f := fun a value => f a * value)

private theorem product_perm {T : Type} {xs ys : List T} (perm : xs.Perm ys) (f : T → Rat) :
    productOver xs f = productOver ys f := by
  induction perm with
  | nil => rfl
  | cons a _ ih =>
    exact congrArg (f a * ·) ih
  | swap a b rest =>
    change f b * (f a * productOver rest f) = f a * (f b * productOver rest f)
    rw [← Rat.mul_assoc, Rat.mul_comm (f b) (f a), Rat.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem product_ne_zero {T : Type} (xs : List T) (f : T → Rat)
    (terms : ∀ x ∈ xs, f x ≠ 0) : productOver xs f ≠ 0 := by
  induction xs with
  | nil =>
    change (1 : Rat) ≠ 0
    decide
  | cons x rest ih =>
    intro zero
    have nz := ih (fun y hy => terms y (List.mem_cons_of_mem _ hy))
    change f x * productOver rest f = 0 at zero
    have cancel : (f x * productOver rest f) / productOver rest f = f x :=
      Rat.mul_div_cancel nz
    rw [zero, Rat.div_def, Rat.zero_mul] at cancel
    exact terms x List.mem_cons_self cancel.symm

/-- Factor a supported joint response table by proper subpattern recursion. -/
def interaction {X : Type} (p : Patterns P) (mass : P → X → Rat) (s : P) (x : X) : Rat :=
  mass s x / productOver (p.proper s).attach (fun t => interaction p mass t.val x)
termination_by p.rank s
decreasing_by exact p.smaller t.property

private theorem interaction_ne_zero {X : Type} (p : Patterns P) (mass : P → X → Rat)
    (x : X) (support : ∀ s, mass s x ≠ 0) (s : P) : interaction p mass s x ≠ 0 := by
  induction rank : p.rank s using Nat.strongRecOn generalizing s with
  | ind r ih =>
    have nz : productOver (p.proper s).attach (fun t => interaction p mass t.val x) ≠ 0 :=
      product_ne_zero _ _ (fun t _ => ih (p.rank t.val) (rank ▸ p.smaller t.property) t.val rfl)
    intro zero
    have eqn : interaction p mass s x *
        productOver (p.proper s).attach (fun t => interaction p mass t.val x) = mass s x := by
      conv => lhs; lhs; rw [interaction]
      rw [Rat.div_mul_cancel nz]
    exact support s (by rw [← eqn, zero, Rat.zero_mul])

private theorem mass_eq_interaction {X : Type} (p : Patterns P) (mass : P → X → Rat)
    (x : X) (support : ∀ s, mass s x ≠ 0) (s : P) :
    mass s x = interaction p mass s x * productOver (p.proper s) (fun t => interaction p mass t x) := by
  have nz : productOver (p.proper s).attach (fun t => interaction p mass t.val x) ≠ 0 :=
    product_ne_zero _ _ (fun t _ => interaction_ne_zero p mass x support t.val)
  rw [← product_attach]
  conv => rhs; lhs; rw [interaction]
  rw [Rat.div_mul_cancel nz]

variable {A : I → Type}

/-- The response odds after flipping one indicator are independent of
the corresponding substantive variable. -/
def HasICIN (p : ResponseMasks I P) (mass : P → ((i : I) → A i) → Rat) : Prop :=
  ∀ s i, p.missing s i = true → ∀ x y,
    (∀ j, j ≠ i → x j = y j) →
    mass s x / mass (p.erase s i) x = mass s y / mass (p.erase s i) y

private theorem odds_of_conditional_eq (a b c d : Rat) (nb : b ≠ 0) (nd : d ≠ 0)
    (ab : a + b ≠ 0) (cd : c + d ≠ 0)
    (h : a / (a + b) = c / (c + d)) : a / b = c / d := by
  have equal : a * (c + d) = c * (a + b) := by
    calc
      _ = (a / (a + b) * (a + b)) * (c + d) := by rw [Rat.div_mul_cancel ab]
      _ = c / (c + d) * ((c + d) * (a + b)) := by rw [h, Rat.mul_assoc, Rat.mul_comm (a + b)]
      _ = _ := by rw [← Rat.mul_assoc, Rat.div_mul_cancel cd]
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_comm a c] at equal
  have cross : a * d = c * b := by grind
  calc
    _ = (d * a) / (d * b) := (scaled_ratio d a b nd).symm
    _ = (b * c) / (b * d) := by rw [Rat.mul_comm d a, cross, Rat.mul_comm c b, Rat.mul_comm d b]
    _ = _ := scaled_ratio b c d nb

theorem hasICIN_of_conditionals (p : ResponseMasks I P) (mass : P → ((i : I) → A i) → Rat)
    (support : ∀ s x, mass s x ≠ 0)
    (pairSupport : ∀ s i x, p.missing s i = true → mass s x + mass (p.erase s i) x ≠ 0)
    (conditionals : ∀ s i, p.missing s i = true → ∀ x y,
      (∀ j, j ≠ i → x j = y j) →
      mass s x / (mass s x + mass (p.erase s i) x) =
        mass s y / (mass s y + mass (p.erase s i) y)) : HasICIN p mass := by
  intro s i missing x y agree
  exact odds_of_conditional_eq _ _ _ _ (support _ _) (support _ _)
    (pairSupport s i x missing) (pairSupport s i y missing) (conditionals s i missing x y agree)

theorem interaction_invariant_at (p : ResponseMasks I P) (mass : P → ((i : I) → A i) → Rat)
    (support : ∀ s x, mass s x ≠ 0) (icin : HasICIN p mass) (s : P) :
    ∀ (i : I), p.missing s i = true → ∀ (x y : (j : I) → A j),
      (∀ j, j ≠ i → x j = y j) → interaction p.toPatterns mass s x = interaction p.toPatterns mass s y := by
  induction rank : p.rank s using Nat.strongRecOn generalizing s with
  | ind r ih =>
    intro i missing x y agree
    let keep := (p.proper s).filter (fun t => p.missing t i)
    let factor := interaction p.toPatterns mass
    have same : productOver keep (fun t => factor t x) = productOver keep (fun t => factor t y) := by
      apply product_congr
      intro t ht
      have prop := List.mem_filter.mp ht
      exact ih (p.rank t) (rank ▸ p.smaller prop.1) t rfl i prop.2 x y agree
    have nonzero : productOver keep (fun t => factor t y) ≠ 0 :=
      product_ne_zero _ _ (fun t _ => interaction_ne_zero p.toPatterns mass y (fun s => support s y) t)
    have split (c : (j : I) → A j) :
        productOver (p.proper s) (fun t => factor t c) =
          mass (p.erase s i) c * productOver keep (fun t => factor t c) := by
      rw [product_partition (p.proper s) (fun t => !(p.missing t i))]
      simp only [Bool.not_not]
      rw [product_perm (p.without s i missing)]
      change factor (p.erase s i) c * productOver (p.proper (p.erase s i)) (fun t => factor t c) * _ = _
      rw [← mass_eq_interaction p.toPatterns mass c (fun s => support s c) (p.erase s i)]
    have odds (c : (j : I) → A j) :
        mass s c / mass (p.erase s i) c = factor s c * productOver keep (fun t => factor t c) := by
      have factored : mass s c = factor s c * (mass (p.erase s i) c * productOver keep (fun t => factor t c)) :=
        (mass_eq_interaction p.toPatterns mass c (fun s => support s c) s).trans (congrArg (factor s c * ·) (split c))
      rw [factored, Rat.mul_comm (mass (p.erase s i) c), ← Rat.mul_assoc, Rat.mul_div_cancel (support _ _)]
    have eqn := icin s i missing x y agree
    rw [odds x, odds y, same] at eqn
    have cancel := congrArg (fun r : Rat => r / productOver keep (fun t => factor t y)) eqn
    simpa only [Rat.mul_div_cancel nonzero] using cancel

private def replaceCoordinate [DecidableEq I] (i : I) (x y : (j : I) → A j) : (j : I) → A j :=
  fun j => if e : j = i then e.symm ▸ y i else x j

private theorem eq_of_agree_on_observed [DecidableEq I] (missing : I → Bool)
    (f : ((i : I) → A i) → Rat) (stable : ∀ i, missing i = true → ∀ x y,
      (∀ j, j ≠ i → x j = y j) → f x = f y)
    (coords : List I) (x y : (i : I) → A i)
    (outside : ∀ i, i ∉ coords → x i = y i)
    (observed : ∀ i, missing i = false → x i = y i) : f x = f y := by
  induction coords generalizing x with
  | nil => exact congrArg f (funext fun i => outside i (by simp))
  | cons i rest ih =>
    let z := replaceCoordinate i x y
    have unchanged : f x = f z := by
      cases hm : missing i with
      | false =>
        apply congrArg f
        funext j
        by_cases eq : j = i
        · subst j
          simpa [z, replaceCoordinate] using observed i hm
        · simp [z, replaceCoordinate, eq]
      | true =>
        apply stable i hm x z
        intro j diff
        simp [z, replaceCoordinate, diff]
    apply unchanged.trans
    apply ih z
    · intro j hj
      by_cases eq : j = i
      · subst j
        simp [z, replaceCoordinate]
      · simpa [z, replaceCoordinate, eq] using outside j (by simp [List.mem_cons, eq, hj])
    · intro j hj
      by_cases eq : j = i
      · subst j
        simp [z, replaceCoordinate]
      · simpa [z, replaceCoordinate, eq] using observed j hj

/-- Sum the response-pattern masses over the supported completions. -/
def observedMass {X : Type} (fiber : P → X → List X) (mass : P → X → Rat) (s : P) (x : X) : Rat :=
  sumOver (fiber s x) (mass s)

/-- On Cartesian support, ICIN identifies each supported full-law cell
from the observed pattern masses through the subpattern recursion. -/
theorem full_law_eq_recover [DecidableEq I] (p : ResponseMasks I P) (coords : List I)
    (enumerates : ∀ i, i ∈ coords)
    (fiber : P → ((i : I) → A i) → List ((i : I) → A i))
    (mass : P → ((i : I) → A i) → Rat) (support : ∀ s x, mass s x ≠ 0)
    (obsSupport : ∀ s x, observedMass fiber mass s x ≠ 0)
    (fiber_agrees : ∀ s x y, y ∈ fiber s x → ∀ i, p.missing s i = false → y i = x i)
    (icin : HasICIN p mass) (s : P) (x : (i : I) → A i) :
    mass s x = recover p.toPatterns fiber (observedMass fiber mass) s x *
      productOver (p.proper s) (fun t => recover p.toPatterns fiber (observedMass fiber mass) t x) := by
  let factor := interaction p.toPatterns mass
  have constant : ∀ s x c, c ∈ fiber s x → factor s c = factor s x := by
    intro s x c hc
    exact eq_of_agree_on_observed (p.missing s) (factor s)
      (interaction_invariant_at p mass support icin s) coords c x
      (fun i hi => False.elim (hi (enumerates i))) (fiber_agrees s x c hc)
  have observes : ∀ s x, observedMass fiber mass s x =
      sumOver (fiber s x) (fun c => factor s c *
        productOver (p.proper s).attach (fun t => factor t.val c)) := by
    intro s x
    unfold observedMass
    apply sum_congr
    intro c _
    rw [product_attach (p.proper s) (fun t => factor t c)]
    exact mass_eq_interaction p.toPatterns mass c (fun t => support t c) s
  have denominatorSupport : ∀ s x, sumOver (fiber s x) (fun c =>
      productOver (p.proper s).attach (fun t => factor t.val c)) ≠ 0 := by
    intro s x zero
    have pull : sumOver (fiber s x) (fun c => factor s c *
        productOver (p.proper s).attach (fun t => factor t.val c)) =
      factor s x * sumOver (fiber s x) (fun c =>
        productOver (p.proper s).attach (fun t => factor t.val c)) := by
      rw [← sum_mul_left]
      apply sum_congr
      intro c hc
      rw [constant s x c hc]
    have observed := observes s x
    rw [pull, zero, Rat.mul_zero] at observed
    exact obsSupport s x observed
  have recovered (t : P) : recover p.toPatterns fiber (observedMass fiber mass) t x = factor t x :=
    recover_eq_factor p.toPatterns fiber (observedMass fiber mass) factor
      constant observes denominatorSupport t x
  rw [mass_eq_interaction p.toPatterns mass x (fun t => support t x) s, recovered s]
  apply congrArg (factor s x * ·)
  exact product_congr _ _ _ (fun t _ => (recovered t).symm)

end
end OpenCausalScience.Papers.NabiEtAl2020.ICIN
