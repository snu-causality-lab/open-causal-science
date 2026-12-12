module
public import OpenCausalScience.Graph.MixedGraph

/-! # Directed suffixes in the exact IDC reduced joint

In R-86 Appendix E, Proposition 6, Case (1a), the causal diagram has a
bow from a treatment to the first vertex of a directed path to the
outcome. The suffix after the treatment avoids the other treatments and
the evidence on the collider-free path. Here the full action set is
`X ∪ moved` and the full joint target is `Y ∪ (Z \ moved)`, as in IDC.

The graph lemma checks that the bow root remains an ancestor in the
induced graph outside the full action set. It also applies to a suffix
that stops at a retained evidence vertex. The choice of the causal
diagram, its path, the bow, and whether IDC retains that vertex are
premises supplied by the application.
https://causalai.net/r86.pdf#page=23
-/

namespace OpenCausalScience.Papers.JaberEtAl2022.CidpReducedJoint

open MixedGraph

@[expose] public section

variable {n : Nat}

/-- A path to an outcome or retained evidence vertex avoids the enlarged
action set if all vertices before the endpoint avoid both the original
actions and the evidence. The endpoint itself may be retained evidence.
The separate root condition covers the length-zero path. -/
theorem root_reaches_reduced_joint (G : MixedGraph n) (X Y Z moved : Fin n → Bool)
    {root endpoint : Fin n}
    (movedFromEvidence : ∀ v, moved v = true → Z v = true)
    (suffix : Reach (fun u v => G.edge u false v true = true ∧
      X u = false ∧ Z u = false) root endpoint)
    (freeEndpoint : X endpoint = false)
    (retainedEndpoint : moved endpoint = false)
    (inJoint : (Y endpoint || Z endpoint) = true) :
    (X root || moved root) = false ∧
      Reach (fun u v => G.edge u false v true = true ∧
        (X u || moved u) = false ∧ (X v || moved v) = false) root endpoint ∧
      (Y endpoint || (Z endpoint && !moved endpoint)) = true := by
  have free_of_outside_evidence (v : Fin n) (outside : Z v = false) : moved v = false := by
    cases present : moved v
    · rfl
    · have impossible := outside.symm.trans (movedFromEvidence v present)
      contradiction
  have survives : ∀ target, Reach (fun u v => G.edge u false v true = true ∧
      X u = false ∧ Z u = false) root target → (X target || moved target) = false →
        (X root || moved root) = false ∧
          Reach (fun u v => G.edge u false v true = true ∧
            (X u || moved u) = false ∧ (X v || moved v) = false) root target := by
    intro target path
    induction path with
    | refl => exact fun kept => ⟨kept, .refl _⟩
    | extend _ edge ih =>
        intro targetKept
        obtain ⟨arrow, free, outside⟩ := edge
        have previousKept := Bool.or_eq_false_iff.mpr ⟨free, free_of_outside_evidence _ outside⟩
        obtain ⟨rootKept, prefixKept⟩ := ih previousKept
        exact ⟨rootKept, .extend prefixKept ⟨arrow, previousKept, targetKept⟩⟩
  obtain ⟨rootKept, pathKept⟩ := survives endpoint suffix
    (Bool.or_eq_false_iff.mpr ⟨freeEndpoint, retainedEndpoint⟩)
  exact ⟨rootKept, pathKept, by simpa [retainedEndpoint] using inJoint⟩

end

end OpenCausalScience.Papers.JaberEtAl2022.CidpReducedJoint
