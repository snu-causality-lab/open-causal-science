import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.FiniteKernels.Coordinates
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.FiniteKernels.Graph

/-! Marginalization of finite DAG factors, including deterministic kernels. -/
namespace SequentialAdjustment

open Graphical Coordinates
open scoped BigOperators

variable {V : Type*} {D : V → Type*} {G : Arrow V} [∀ v, Fintype (D v)]

structure FiniteKernels (G : Arrow V) (D : V → Type*) [∀ v, Fintype (D v)] where
  probability : ∀ v, Values D → D v → ℝ
  parentLocal :
    ∀ v x y, (∀ u, G u v → x u = y u) → probability v x = probability v y
  normalizes : ∀ v x, ∑ a, probability v x a = 1

namespace FiniteKernels

variable (K : FiniteKernels G D)

noncomputable def joint (S : Finset V) (x : Values D) : ℝ :=
  ∏ v ∈ S, K.probability v x (x v)

theorem joint_local {S : Finset V} (ancestral : Ancestral G (S : Set V)) :
    Local S (K.joint S) := by
  intro x y agree
  apply Finset.prod_congr rfl
  intro v hv
  rw [K.parentLocal v x y (fun u huv => agree u (ancestral huv hv)), agree v hv]

variable [DecidableEq V]

private theorem probability_update_of_no_arrow {u v : V} (noArrow : ¬ G u v)
    (x : Values D) (a : D u) : K.probability v (Function.update x u a) = K.probability v x := by
  apply K.parentLocal
  intro w edge
  have hwu : w ≠ u := fun eq => noArrow (eq ▸ edge)
  exact Function.update_of_ne hwu _ _

private theorem sumOver_sink {S : Finset V} {v : V} (hv : v ∈ S)
    (sink : ∀ u ∈ S, ¬ G v u) {A : Finset V} (hvA : v ∉ A)
    (f : Values D → ℝ) (hf : Local A f) (x : Values D) :
    sumOver {v} (fun y => K.joint S y * f y) x = K.joint (S.erase v) x * f x := by
  rw [sumOver_singleton]
  have rest (a : D v) : K.joint (S.erase v) (Function.update x v a) = K.joint (S.erase v) x := by
    apply Finset.prod_congr rfl
    intro u hu
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
    rw [K.probability_update_of_no_arrow (sink u hu), Function.update_of_ne hne]
  have weights (a : D v) : f (Function.update x v a) = f x := by
    apply hf
    intro u hu
    have hne : u ≠ v := fun eq => hvA (eq ▸ hu)
    exact Function.update_of_ne hne _ _
  have split (y : Values D) :
      K.joint S y = K.probability v y (y v) * K.joint (S.erase v) y :=
    (Finset.mul_prod_erase S _ hv).symm
  simp_rw [split, K.probability_update_of_no_arrow (sink v hv), Function.update_self,
    rest, weights, mul_assoc, ← Finset.sum_mul, K.normalizes, one_mul]

/-- In an ancestral marginal, all other factors sum out. The same
elimination works in the presence of any test function on the ancestral set. -/
theorem marginalize_ancestral (acyclic : ∀ v, ¬ Directed G v v)
    {A C S : Finset V} (ancestral : Ancestral G (A : Set V)) (fixed : C ⊆ A)
    (sub : A ⊆ S) (f : Values D → ℝ) (hf : Local A f) (x : Values D) :
    sumOver (S \ C) (fun y => K.joint S y * f y) x =
      sumOver (A \ C) (fun y => K.joint A y * f y) x := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : S = A
  · subst S
    rfl
  have nonempty : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr
    (fun ss => h (Finset.Subset.antisymm ss sub))
  obtain ⟨v, hv, maximal⟩ := exists_directed_maximal acyclic (S \ A) nonempty
  obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hv
  have hvC : v ∉ C := fun hc => hvA (fixed hc)
  have sink : ∀ u ∈ S, ¬ G v u := by
    intro u hu edge
    by_cases huA : u ∈ A
    · exact hvA (ancestral edge huA)
    · exact maximal u (Finset.mem_sdiff.mpr ⟨hu, huA⟩) (.single edge)
  have hfree : S \ C = (S.erase v \ C) ∪ {v} := by
    ext u
    by_cases h : u = v
    · subst u
      simp [hvS, hvC]
    · simp [h]
  have hdisjoint : Disjoint (S.erase v \ C) ({v} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro w hw hsv
    have eq : w = v := Finset.mem_singleton.mp hsv
    subst w
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1 rfl
  rw [hfree, sumOver_union hdisjoint]
  rw [show sumOver ({v} : Finset V) (fun y => K.joint S y * f y) =
      (fun y => K.joint (S.erase v) y * f y) from funext (K.sumOver_sink hvS sink hvA f hf)]
  exact ih (S.erase v) (Finset.erase_ssubset hvS)
    (fun w hw => Finset.mem_erase.mpr ⟨fun eq => hvA (eq ▸ hw), sub hw⟩)

theorem normalized_joint [Fintype V] (acyclic : ∀ v, ¬ Directed G v v) (x : Values D) :
    ∑ y, K.joint Finset.univ y = 1 := by
  have h := K.marginalize_ancestral acyclic (A := ∅) (C := ∅) (S := Finset.univ)
    (by simp [Ancestral]) (by simp) (by simp) (fun _ => 1) (fun _ _ _ => rfl) x
  rw [sumOver_complement] at h
  simpa [Agrees, joint] using h

end FiniteKernels
end SequentialAdjustment
