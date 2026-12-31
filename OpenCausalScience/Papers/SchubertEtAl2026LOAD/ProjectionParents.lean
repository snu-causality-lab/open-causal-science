module
public import OpenCausalScience.Papers.WitteEtAl2020.ForbiddenProjection

/-! # Outcome parents under the larger LOAD projection cut

The directed part of Lemma 4.4. The parent-set equality for a finite DAG
follows from Witte et al. (2020), Proposition 10. A larger descendant mask
can be used if its added vertices cannot reach the outcome. This result
concerns graph-defined parent sets, and does not identify compelled arrows.

Source: https://proceedings.mlr.press/v300/schubert26a.html
-/

namespace OpenCausalScience.Papers.SchubertEtAl2026LOAD.ProjectionParents

open HenckelEtAl2022.DAGOSet
open WitteEtAl2020.ForbiddenProjection

@[expose] public section

variable {n : Nat}

def atVertex (x v : Fin n) : Bool := v == x

/-- The larger LOAD cut, with the treatment and outcome retained. -/
def Removed (possible : Fin n → Prop) (x y v : Fin n) : Prop :=
  possible v ∧ v ≠ x ∧ v ≠ y

def ProjectedParent (G : DAG n) (possible : Fin n → Prop) (x y v : Fin n) : Prop :=
  v ≠ x ∧ v ≠ y ∧ ¬ possible v ∧ DirectedPath G (Removed possible x y) v y

private theorem old_path {G : DAG n} {possible : Fin n → Prop} {x y v w : Fin n}
    (reaches : ∀ a, possible a → G.DirectedWalk a y → G.DirectedWalk x a)
    (path : DirectedPath G (Removed possible x y) v w)
    (outcome : w = y) :
    DirectedPath G (Marginalized G (atVertex x) (atVertex y)) v w := by
  induction path with
  | single edge => exact .single edge
  | @prepend _ mid endpoint edge hidden tail ih =>
    have xOff : atVertex x mid = false := by simp [atVertex, hidden.2.1]
    have yOff : atVertex y mid = false := by simp [atVertex, hidden.2.2]
    have midReach : G.DirectedWalk mid y := outcome ▸ tail.to_walk
    have proper : DirectedPath G (fun w => atVertex x w = false) mid endpoint :=
      tail.relax (fun a h => by simp [atVertex, h.2.1])
    have causal : CausalNode G (atVertex x) (atVertex y) mid :=
      causal_node_iff.mpr ⟨xOff, ⟨x, by simp [atVertex], reaches mid hidden.1 midReach⟩,
        endpoint, by simp [atVertex, outcome], .inr proper⟩
    exact .prepend edge ⟨causal_node_forbidden causal, xOff, yOff⟩ (ih outcome)

/-- Enlarging the cut beyond treatment descendants preserves the O-set
provided that each additional candidate is a nonancestor of the outcome
in the directed graph. The theorem also needs an actual directed causal path. -/
theorem enlarged_cut_projected_parent_iff_o_set (G : DAG n)
    (possible : Fin n → Prop) (x y v : Fin n) (distinct : x ≠ y)
    (treatmentPath : G.DirectedWalk x y)
    (contains : ∀ a, G.DirectedWalk x a → possible a)
    (reaches : ∀ a, possible a → G.DirectedWalk a y → G.DirectedWalk x a) :
    ProjectedParent G possible x y v ↔ OSet G (atVertex x) (atVertex y) v := by
  have disjoint : ∀ w, atVertex y w = true → atVertex x w = false := by
    intro w hw
    have equal : w = y := by simpa [atVertex] using hw
    subst w
    simp [atVertex, Ne.symm distinct]
  have descended : ∀ w, atVertex y w = true → TreatmentAncestor G (atVertex x) w := by
    intro w hw
    have equal : w = y := by simpa [atVertex] using hw
    subst w
    exact ⟨x, by simp [atVertex], treatmentPath⟩
  rw [o_set_iff_projected_parent G (atVertex x) (atVertex y) disjoint descended v]
  constructor
  · rintro ⟨outsideX, outsideY, retained, path⟩
    refine ⟨by simp [atVertex, outsideX], by simp [atVertex, outsideY], y, by simp [atVertex],
      ?_, ?_, old_path reaches path rfl⟩
    · intro hidden
      obtain ⟨a, aTreatment, walk⟩ := treatment_ancestor_of_forbidden hidden.1 hidden.2.1
      have equal : a = x := by simpa [atVertex] using aTreatment
      subst a
      exact retained (contains v walk)
    · intro hidden
      have atOutcome : atVertex y y = true := by simp [atVertex]
      exact Bool.noConfusion (atOutcome.symm.trans hidden.2.2)
  · rintro ⟨outsideX, outsideY, w, outcome, retained, _, path⟩
    have equal : w = y := by simpa [atVertex] using outcome
    subst w
    refine ⟨by simpa [atVertex] using outsideX, by simpa [atVertex] using outsideY,
      ?_, path.relax ?_⟩
    · intro vp
      have proper : DirectedPath G (fun a => atVertex x a = false) v y :=
        path.relax (fun _ h => h.2.1)
      have causal : CausalNode G (atVertex x) (atVertex y) v :=
        causal_node_iff.mpr ⟨outsideX, ⟨x, by simp [atVertex], reaches v vp path.to_walk⟩,
          y, by simp [atVertex], .inr proper⟩
      exact retained ⟨causal_node_forbidden causal, outsideX, outsideY⟩
    · intro a hidden
      obtain ⟨start, startTreatment, walk⟩ := treatment_ancestor_of_forbidden hidden.1 hidden.2.1
      have same : start = x := by simpa [atVertex] using startTreatment
      subst start
      exact ⟨contains a walk, by simpa [atVertex] using hidden.2.1,
        by simpa [atVertex] using hidden.2.2⟩

theorem dag_modified_projection_parent_iff_o_set (G : DAG n)
    (x y v : Fin n) (distinct : x ≠ y) (treatmentPath : G.DirectedWalk x y) :
    ProjectedParent G (G.DirectedWalk x) x y v ↔ OSet G (atVertex x) (atVertex y) v :=
  enlarged_cut_projected_parent_iff_o_set G (G.DirectedWalk x) x y v distinct treatmentPath
    (fun _ h => h) (fun _ h _ => h)

end
end OpenCausalScience.Papers.SchubertEtAl2026LOAD.ProjectionParents
