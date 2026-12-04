module
public import OpenCausalScience.Papers.VermaPearl1990.Equivalence

/-! Reordering a source clique preserves the DAG signature. This
justifies the within-clique orientation factor of clique picking when
the clique occurs in the topological prefix. -/

namespace OpenCausalScience.Papers.WienobstEtAl2023.SourceClique

open VermaPearl1990.DAGEquivalence
open VermaPearl1990.Equivalence
open Chickering1995.Transformation

@[expose] public section

variable {n : Nat}

def reorient (G : DAG n) (inClique : Fin n → Bool) (position : Fin n → Nat) (offset : Nat)
    (source : ∀ {u v}, inClique v = true → G.edge u v = true → inClique u = true)
    (bounded : ∀ v, inClique v = true → position v < offset) : DAG n where
  edge u v := if inClique u && inClique v then decide (position u < position v) else G.edge u v
  rank v := if inClique v then position v else offset + G.rank v
  edge_increases u v h := by
    cases first : inClique u <;> cases second : inClique v
    · have edge : G.edge u v = true := by simpa [first, second] using h
      simpa [first, second] using Nat.add_lt_add_left (G.edge_increases _ _ edge) offset
    · have edge : G.edge u v = true := by simpa [first, second] using h
      have inside := source second edge
      simp [first] at inside
    · have within := bounded u first
      change position u < offset + G.rank v
      omega
    · simpa [first, second] using h

theorem reoriented_same_signature (G : DAG n) (inClique : Fin n → Bool)
    (position : Fin n → Nat) (offset : Nat)
    (source : ∀ {u v}, inClique v = true → G.edge u v = true → inClique u = true)
    (bounded : ∀ v, inClique v = true → position v < offset)
    (injective : ∀ {u v}, inClique u = true → inClique v = true → position u = position v → u = v)
    (clique : ∀ {u v}, u ≠ v → inClique u = true → inClique v = true → Adjacent G u v) :
    SameSignature G (reorient G inClique position offset source bounded) := by
  let H := reorient G inClique position offset source bounded
  have skeleton (u v : Fin n) : Adjacent G u v ↔ Adjacent H u v := by
    cases hu : inClique u <;> cases hv : inClique v
    · simp [Adjacent, reorient, H, hu, hv]
    · simp [Adjacent, reorient, H, hu, hv]
    · simp [Adjacent, reorient, H, hu, hv]
    · constructor
      · intro present
        have ne : u ≠ v := by
          intro same
          subst v
          exact G.no_directed_cycle u (.single (present.elim id id))
        have different : position u ≠ position v := fun eq => ne (injective hu hv eq)
        simpa [Adjacent, reorient, H, hu, hv] using Nat.lt_or_gt_of_ne different
      · intro present
        have direction : position u < position v ∨ position v < position u := by
          simpa [Adjacent, reorient, H, hu, hv] using present
        exact clique (fun same => by subst v; simp at direction) hu hv
  have parentsInside {u v : Fin n} (inside : inClique v = true) (edge : H.edge u v = true) :
      inClique u = true := by
    cases hu : inClique u
    · have original : G.edge u v = true := by simpa [H, reorient, hu, inside] using edge
      have kept := source inside original
      simp [hu] at kept
    · rfl
  have incoming_eq {u v : Fin n} (outside : inClique v = false) : H.edge u v = G.edge u v := by
    simp [H, reorient, outside]
  refine ⟨skeleton, ?_⟩
  intro a b c
  change UnshieldedCollider G a b c ↔ UnshieldedCollider H a b c
  cases inside : inClique b
  · simp only [UnshieldedCollider, HeadToHead, incoming_eq inside, ← skeleton a c]
  · constructor
    · rintro ⟨distinct, absent, left, right⟩
      exact False.elim (absent (clique distinct (source inside left) (source inside right)))
    · rintro ⟨distinct, absent, left, right⟩
      exact False.elim (absent ((skeleton a c).mp
        (clique distinct (parentsInside inside left) (parentsInside inside right))))

end
end OpenCausalScience.Papers.WienobstEtAl2023.SourceClique
