import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.FiniteKernels.Probability
import Mathlib.Data.Fintype.Pi

/-! Summation over coordinates of a finite product with vertex-dependent alphabets. -/
namespace SequentialAdjustment.Coordinates

open scoped BigOperators Classical

variable {V : Type*} {D : V → Type*}

abbrev Values (D : V → Type*) := (v : V) → D v
abbrev Partial (D : V → Type*) (S : Finset V) := (v : S) → D v.val

def Agrees (S : Finset V) (x y : Values D) : Prop := ∀ v ∈ S, x v = y v

def Local (S : Finset V) (f : Values D → α) : Prop :=
  ∀ ⦃x y⦄, Agrees S x y → f x = f y

theorem Local.mono {S T : Finset V} {f : Values D → α} (h : Local S f) (sub : S ⊆ T) :
    Local T f := by
  intro x y agree
  exact h (fun v hv => agree v (sub hv))

theorem Local.mul {S : Finset V} {f g : Values D → ℝ} (hf : Local S f) (hg : Local S g) :
    Local S (fun x => f x * g x) := by
  intro x y agree
  exact congrArg₂ (· * ·) (hf agree) (hg agree)

variable [DecidableEq V]

def replace {S : Finset V} (a : Partial D S) (x : Values D) : Values D :=
  fun v => if hv : v ∈ S then a ⟨v, hv⟩ else x v

@[simp] theorem replace_mem {S : Finset V} (a : Partial D S) (x : Values D) (v : S) :
    replace a x v.val = a v := by
  simp [replace, v.property]

theorem replace_not_mem {S : Finset V} (a : Partial D S) (x : Values D)
    {v : V} (hv : v ∉ S) : replace a x v = x v := by
  simp [replace, hv]

variable [∀ v, Fintype (D v)]

noncomputable def sumOver (S : Finset V) (f : Values D → ℝ) (x : Values D) : ℝ :=
  ∑ a : Partial D S, f (replace a x)

@[simp] theorem sumOver_empty (f : Values D → ℝ) (x : Values D) : sumOver ∅ f x = f x := by
  have h (a : Partial D ∅) : replace a x = x := by
    funext v
    simp [replace]
  simp only [sumOver, h]
  let : Unique (Partial D ∅) := {
    default := fun v => (Finset.notMem_empty v.val v.property).elim
    uniq := fun a => funext (fun v => (Finset.notMem_empty v.val v.property).elim)
  }
  exact Fintype.sum_unique _

private def unionValues {S T : Finset V} (h : Disjoint S T) :
    Partial D (S ∪ T) ≃ Partial D S × Partial D T where
  toFun a := (fun v => a ⟨v.val, Finset.mem_union_left _ v.property⟩,
    fun v => a ⟨v.val, Finset.mem_union_right _ v.property⟩)
  invFun a v := if hv : v.val ∈ S then a.1 ⟨v.val, hv⟩
    else a.2 ⟨v.val, (Finset.mem_union.mp v.property).resolve_left hv⟩
  left_inv a := by
    funext v
    dsimp
    split <;> rfl
  right_inv a := by
    apply Prod.ext
    · funext v
      simp [v.property]
    · funext v
      have hv : v.val ∉ S := fun hs => Finset.disjoint_left.mp h hs v.property
      simp [hv]

theorem sumOver_union {S T : Finset V} (h : Disjoint S T)
    (f : Values D → ℝ) (x : Values D) :
    sumOver (S ∪ T) f x = sumOver S (sumOver T f) x := by
  let e : Partial D (S ∪ T) ≃ Partial D S × Partial D T := unionValues h
  have update (a : Partial D S × Partial D T) :
      replace (e.symm a) x = replace a.2 (replace a.1 x) := by
    funext v
    by_cases hs : v ∈ S
    · have ht : v ∉ T := fun ht => Finset.disjoint_left.mp h hs ht
      simp [replace, e, unionValues, hs, ht]
    · by_cases ht : v ∈ T
      · simp [replace, e, unionValues, hs, ht]
      · simp [replace, hs, ht]
  unfold sumOver
  rw [← e.symm.sum_comp (fun a => f (replace a x)), Fintype.sum_prod_type]
  simp only [update]

theorem sumOver_singleton (v : V) (f : Values D → ℝ) (x : Values D) :
    sumOver {v} f x = ∑ a : D v, f (Function.update x v a) := by
  let e : D v ≃ Partial D ({v} : Finset V) := {
    toFun := fun a w => (Finset.mem_singleton.mp w.property).symm ▸ a
    invFun := fun a => a ⟨v, Finset.mem_singleton_self v⟩
    left_inv := fun _ => rfl
    right_inv := fun a => by
      funext w
      obtain ⟨u, hu⟩ := w
      rw [Finset.mem_singleton] at hu
      subst u
      rfl
  }
  unfold sumOver
  rw [← e.sum_comp (fun a => f (replace a x))]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  funext u
  by_cases hu : u = v
  · subst u
    simp [replace, e]
  · simp [replace, hu]

/-- With the common coordinates fixed, functions on the two disjoint parts
can be summed separately. -/
theorem sumOver_mul_of_local {C L R : Finset V} (hlr : Disjoint L R)
    (hcl : Disjoint C L) (hcr : Disjoint C R)
    {f g : Values D → ℝ} (hf : Local (C ∪ L) f) (hg : Local (C ∪ R) g) (x : Values D) :
    sumOver (L ∪ R) (fun y => f y * g y) x = sumOver L f x * sumOver R g x := by
  rw [sumOver_union hlr]
  unfold sumOver
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  · apply hf
    intro v hv
    apply replace_not_mem
    rcases Finset.mem_union.mp hv with hc | hl
    · exact fun hr => Finset.disjoint_left.mp hcr hc hr
    · exact fun hr => Finset.disjoint_left.mp hlr hl hr
  · apply hg
    intro v hv
    by_cases hr : v ∈ R
    · simp [replace, hr]
    · have hc : v ∈ C := (Finset.mem_union.mp hv).resolve_right hr
      have hl : v ∉ L := fun hl => Finset.disjoint_left.mp hcl hc hl
      simp [replace, hr, hl]

/-- Summing over the complement of (S) is summing over a fibre of observation on (S). -/
theorem sumOver_complement [Fintype V] (S : Finset V) (f : Values D → ℝ) (x : Values D) :
    sumOver (Finset.univ \ S) f x = ∑ y, if Agrees S x y then f y else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold sumOver
  refine Finset.sum_bij' (fun a _ => replace a x) (fun y _ v => y v.val) ?_ ?_ ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    exact (replace_not_mem a x (fun hh => (Finset.mem_sdiff.mp hh).2 hv)).symm
  · intro y _
    exact Finset.mem_univ _
  · intro a _
    funext v
    exact replace_mem a x v
  · intro y hy
    funext v
    have h := (Finset.mem_filter.mp hy).2
    by_cases hv : v ∈ S
    · simpa [replace, hv] using h v hv
    · simp [replace, hv]
  · intro a _
    rfl

end SequentialAdjustment.Coordinates
