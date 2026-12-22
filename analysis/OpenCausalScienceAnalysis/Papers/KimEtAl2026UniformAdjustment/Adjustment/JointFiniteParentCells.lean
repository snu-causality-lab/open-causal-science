import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensitySmooth

namespace NPAdjustment.JointFiniteParentCells

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open NPAdjustment.JointPropensity.Smoothing (eventMass)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → Type*} [∀ v, Fintype (D v)]
  {G : Arrow V}

omit [Fintype V] in
private theorem ancestral_add_vertex {A : Finset V} {v : V}
    (ancestral : Ancestral G (A : Set V)) (parents : ∀ u, G u v → u ∈ A) :
    Ancestral G ((A ∪ {v} : Finset V) : Set V) := by
  intro u w edge included
  rcases Finset.mem_union.mp (show w ∈ A ∪ {v} from included) with old | new
  · exact Finset.mem_union_left _ (ancestral edge old)
  · have equal : w = v := Finset.mem_singleton.mp new
    exact Finset.mem_union_left _ (parents u (equal ▸ edge))

private theorem marginal_expectation (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    {A : Finset V} (ancestral : Ancestral G (A : Set V)) (f : Values D → ℝ) (fLocal : Local A f)
    (x : Values D) :
    (∑ row, K.joint Finset.univ row * f row) = sumOver A (fun row => K.joint A row * f row) x := by
  have h := K.marginalize_ancestral acyclic (A := A) (C := ∅) (S := Finset.univ)
    ancestral (by simp) (Finset.subset_univ _) f fLocal x
  rw [sumOver_complement] at h
  simpa [Agrees] using h

/-- In a finite DAG factorization, the joint mass inside an earlier-coordinate
stratum factors into its stratum mass and the vertex's parent kernel. The
stratum need only determine the parents, and can omit other predecessors. -/
theorem parent_cell_factorization {S : Type*} (K : FiniteKernels G D)
    (acyclic : ∀ v, ¬ Directed G v v) {A : Finset V} {v : V}
    (ancestral : Ancestral G (A : Set V)) (outside : v ∉ A) (parents : ∀ u, G u v → u ∈ A)
    (cov : Values D → S) (covLocal : Local A cov)
    (determinesParents : ∀ {x y}, cov x = cov y → ∀ u, G u v → x u = y u)
    (x : Values D) (label : D v) :
    eventMass K (fun row => cov row = cov x ∧ row v = label) =
      eventMass K (fun row => cov row = cov x) * K.probability v x label := by
  classical
  let f : Values D → ℝ := fun row => if cov row = cov x then 1 else 0
  let q : D v → ℝ := fun a => if a = label then 1 else 0
  let weight := K.probability v x label
  have fLocal : Local A f := fun {_ _} h => congrArg (fun c => if c = cov x then (1 : ℝ) else 0) (covLocal h)
  have qLocal : Local ({v} : Finset V) (fun row : Values D => q (row v)) :=
    fun {_ _} agree => congrArg q (agree v (by simp))
  have expandedLocal : Local (A ∪ {v}) (fun row : Values D => f row * q (row v)) :=
    (fLocal.mono (fun _ h => Finset.mem_union_left _ h)).mul
      (qLocal.mono (fun _ h => Finset.mem_union_right _ h))
  have disjoint : Disjoint A ({v} : Finset V) := by simp [outside]
  have bothEvent : eventMass K (fun row => cov row = cov x ∧ row v = label) =
      ∑ row, K.joint Finset.univ row * (f row * q (row v)) := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro row _
    by_cases inFibre : cov row = cov x <;> by_cases inCell : row v = label <;> simp [f, q, inFibre, inCell]
  have fibreEvent : eventMass K (fun row => cov row = cov x) =
      ∑ row, K.joint Finset.univ row * f row := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro row _
    by_cases inFibre : cov row = cov x <;> simp [f, inFibre]
  have factor (row : Values D) : K.joint (A ∪ {v}) row * (f row * q (row v)) =
      (K.joint A row * f row) * (weight * q (row v)) := by
    have expand : K.joint (A ∪ {v}) row = K.joint A row * K.probability v row (row v) := by
      simp only [FiniteKernels.joint, Finset.prod_union disjoint, Finset.prod_singleton]
    rw [expand]
    by_cases inFibre : cov row = cov x
    · by_cases labelEq : row v = label
      · have sameParent := K.parentLocal v row x (determinesParents inFibre)
        simp [f, q, weight, inFibre, labelEq, sameParent]
      · simp [q, labelEq]
    · simp [f, inFibre]
  have groupedLocal : Local A (fun row => K.joint A row * f row) := (K.joint_local ancestral).mul fLocal
  have weightLocal : Local ({v} : Finset V) (fun row : Values D => weight * q (row v)) :=
    fun {_ _} agree => congrArg (fun b => weight * b) (qLocal agree)
  have split := sumOver_mul_of_local (C := ∅) disjoint (by simp) (by simp)
    (by simpa using groupedLocal) (by simpa using weightLocal) x
  rw [bothEvent, fibreEvent, marginal_expectation K acyclic ancestral f fLocal x,
    marginal_expectation K acyclic (ancestral_add_vertex ancestral parents) _ expandedLocal x]
  calc
    _ = sumOver (A ∪ {v}) (fun row => (K.joint A row * f row) * (weight * q (row v))) x := by
      congr 1
      exact funext factor
    _ = sumOver A (fun row => K.joint A row * f row) x *
        sumOver {v} (fun row => weight * q (row v)) x := split
    _ = _ := by
      rw [sumOver_singleton]
      simp [q, weight]

end NPAdjustment.JointFiniteParentCells

#print axioms NPAdjustment.JointFiniteParentCells.parent_cell_factorization
