import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityRouting

/-! The three omitted-vertex path shapes supply the input ports of the parity model. -/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting

variable {Full Root : Type} {vis : Full → Prop} {g : Graph Full}
variable {Noise : Full → Type} {d : Routes g vis Root} {n m : Nat}

/-- A direct parent of a proper causal vertex supplies the one report. -/
def parentLayout (readout : Fin 1 → Obs vis) (suffix : Fin (m + 1) → Obs vis)
    (distinct : Function.Injective (Sum.elim readout suffix))
    (own : Noise (readout 0).val → Bool) (input : d.directed (readout 0) (suffix 0))
    (copy : ∀ i : Fin m, d.directed (suffix i.castSucc) (suffix i.succ)) :
    Layout d Noise 0 m where
  reporter := readout
  suffix := suffix
  distinct := distinct
  header := .local own
  seed i := i.elim0
  previous i := i.elim0
  next i := i.elim0
  finish := .firstParent input
  copy := copy

private theorem hidden_index (root : Fin (n + 1) → Root) (i : Fin (n + 1)) :
    Fin.cases (Seed.hidden (vis := vis) (Noise := Noise) (root 0))
      (fun j => Seed.hidden (root j.succ)) i = Seed.hidden (root i) := by
  exact Fin.cases rfl (fun j => Fin.cases_succ j) i

/-- Every edge of a bidirected chain supplies a hidden fork input to the
two incident vertices. The left reported vertex reads its incident bit. -/
def spouseLayout (reporter : Fin (n + 1) → Obs vis) (suffix : Fin (m + 1) → Obs vis)
    (distinct : Function.Injective (Sum.elim reporter suffix))
    (root : Fin (n + 1) → Root) (head : d.shared (root 0) (reporter 0))
    (leftPort : ∀ i : Fin n, d.shared (root i.castSucc) (reporter i.succ))
    (rightPort : ∀ i : Fin n, d.shared (root i.succ) (reporter i.succ))
    (lastPort : d.shared (root (Fin.last n)) (suffix 0))
    (copy : ∀ i : Fin m, d.directed (suffix i.castSucc) (suffix i.succ)) :
    Layout d Noise n m where
  reporter := reporter
  suffix := suffix
  distinct := distinct
  header := .hidden (root 0) head
  seed i := .hidden (root i.succ)
  previous i := by
    change Port d Noise (reporter 0) (reporter i.succ) _
      (Fin.cases (Seed.hidden (root 0)) (fun j => Seed.hidden (root j.succ)) i.castSucc)
    rw [hidden_index]
    exact .hidden _ (leftPort i)
  next i := .hidden _ (rightPort i)
  finish := by
    change Port d Noise (reporter 0) (suffix 0) _
      (Fin.cases (Seed.hidden (root 0)) (fun j => Seed.hidden (root j.succ)) (Fin.last n))
    rw [hidden_index]
    exact .hidden _ lastPort
  copy := copy

/-- The first arrow points from the left report into the first collider.
The remaining edges provide independent hidden fork inputs. -/
def parentSpouseLayout (reporter : Fin (n + 2) → Obs vis) (suffix : Fin (m + 1) → Obs vis)
    (distinct : Function.Injective (Sum.elim reporter suffix))
    (own : Noise (reporter 0).val → Bool) (root : Fin (n + 1) → Root)
    (head : d.directed (reporter 0) (reporter (0 : Fin (n + 1)).succ))
    (leftPort : ∀ i : Fin n, d.shared (root i.castSucc) (reporter i.succ.succ))
    (rightPort : ∀ i : Fin (n + 1), d.shared (root i) (reporter i.succ))
    (lastPort : d.shared (root (Fin.last n)) (suffix 0))
    (copy : ∀ i : Fin m, d.directed (suffix i.castSucc) (suffix i.succ)) :
    Layout d Noise (n + 1) m where
  reporter := reporter
  suffix := suffix
  distinct := distinct
  header := .local own
  seed i := .hidden (root i)
  previous i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .firstParent head
    · exact .hidden _ (leftPort j)
  next i := .hidden _ (rightPort i)
  finish := .hidden _ lastPort
  copy := copy

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.parentLayout
#print axioms NPAdjustment.JointParity.spouseLayout
#print axioms NPAdjustment.JointParity.parentSpouseLayout
