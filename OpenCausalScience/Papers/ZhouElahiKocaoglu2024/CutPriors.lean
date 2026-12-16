module
public import Std

/-! Zhou, Elahi and Kocaoglu (NeurIPS 2024), Eq. (8) and Definition 4.
Cut configurations partition the observational DAG list. Their
multiplicities are the numerators of the uniform-MEC prior.
https://proceedings.neurips.cc/paper_files/paper/2024/hash/113e6f1d94af5df4f306fbcb3f82339f-Abstract-Conference.html -/

namespace OpenCausalScience.Papers.ZhouElahiKocaoglu2024.CutPriors

@[expose] public section

variable {D K : Type} [DecidableEq K]

/-- Count entries of the DAG list with the chosen cut signature. -/
def multiplicity (signature : D → K) (k : K) : List D → Nat
  | [] => 0
  | d :: rest => (if signature d = k then 1 else 0) + multiplicity signature k rest

private theorem count_when_absent (k : K) (keys : List K) (absent : k ∉ keys) :
    multiplicity id k keys = 0 := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    have different : key ≠ k := fun eq => absent (eq ▸ List.mem_cons_self)
    have tailAbsent : k ∉ rest := fun mem => absent (List.mem_cons_of_mem _ mem)
    simpa [multiplicity, different] using ih tailAbsent

private theorem count_when_unique (k : K) (keys : List K) (unique : keys.Nodup)
    (present : k ∈ keys) : multiplicity id k keys = 1 := by
  induction keys with
  | nil => simp at present
  | cons key rest ih =>
    obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    by_cases same : key = k
    · subst key
      have zero := count_when_absent k rest absent
      simp [multiplicity] at zero ⊢
      omega
    · have tailPresent : k ∈ rest := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      simpa [multiplicity, same] using ih tailUnique tailPresent

private theorem sum_multiplicity_cons (signature : D → K) (g : D) (graphs : List D)
    (keys : List K) :
    (keys.map fun k => multiplicity signature k (g :: graphs)).sum =
      (keys.map fun k => multiplicity signature k graphs).sum + multiplicity id (signature g) keys := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases same : signature g = key
    · simp only [multiplicity, id_eq, same, ↓reduceIte]; omega
    · simp only [multiplicity, id_eq, same, Ne.symm same, ↓reduceIte]; omega

/-- The cut prior numerators sum to the denominator of Eq. (8).
A list that enumerates each graph once gives cardinalities of the
corresponding classes. -/
theorem sum_cut_multiplicities (signature : D → K) (graphs : List D) (keys : List K)
    (unique : keys.Nodup) (covers : ∀ g ∈ graphs, signature g ∈ keys) :
    (keys.map fun k => multiplicity signature k graphs).sum = graphs.length := by
  induction graphs with
  | nil =>
    induction keys with
    | nil => rfl
    | cons key rest ih =>
      simpa [multiplicity] using ih (List.nodup_cons.mp unique).2 (by simp)
  | cons g rest ih =>
    rw [sum_multiplicity_cons, ih (fun d mem => covers d (List.mem_cons_of_mem _ mem)),
      count_when_unique _ _ unique (covers g List.mem_cons_self)]
    rfl

/-- Across an edge-separating intervention family, agreement on every
crossing-edge orientation gives agreement on the entire common skeleton. -/
theorem orientations_agree_of_separating_cuts {V : Type}
    (edge : V → V → Bool) (targets : List (V → Bool)) (left right : V → V → Bool)
    (separates : ∀ u v, edge u v = true → ∃ t ∈ targets, t u ≠ t v)
    (agree : ∀ t ∈ targets, ∀ u v, edge u v = true → t u ≠ t v → left u v = right u v) :
    ∀ u v, edge u v = true → left u v = right u v := by
  intro u v adjacent
  obtain ⟨t, inFamily, different⟩ := separates u v adjacent
  exact agree t inFamily u v adjacent different

/-- For the complete three-vertex skeleton, all six topological orders
give distinct DAGs with the same observational equivalences. -/
def triangleOrders : List (List (Fin 3)) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [2, 0, 1], [1, 2, 0], [2, 1, 0]]

/-- Sorted parents of vertex 0 are a signature for the singleton cut.
The orientation of the opposite edge is outside the cut. -/
def triangleCut (order : List (Fin 3)) : List (Fin 3) :=
  (List.finRange 3).filter (order.takeWhile (· != 0)).contains

theorem triangle_prior_numerators :
    ([[], [1, 2], [1], [2]].map fun k => multiplicity triangleCut k triangleOrders) =
      [2, 2, 1, 1] := by decide

end
end OpenCausalScience.Papers.ZhouElahiKocaoglu2024.CutPriors
