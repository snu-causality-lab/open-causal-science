module
public import OpenCausalScience.Papers.Meek1995.Closure

/-! # The graph-class partition in IDGraphs

Algorithm 1 and Theorem 3(iii). Each split adds one orientation or its
reverse, then applies sound Meek rounds. The theorem counts the leaf
classes containing a given DAG, with no assumption about the choice of
the unresolved edge. Finding the shortest offending path and proving
the causal distinctions between different leaves are separate results.
Source: https://proceedings.mlr.press/v130/guo21c/guo21c.pdf
-/

namespace OpenCausalScience.Papers.GuoPerkovic2021.IDGraphsPartition

open Meek1995.Closure

@[expose] public section

variable {n : Nat}

def impose (fixed : Orientations n) (u v : Fin n) : Orientations n :=
  fun a b => fixed a b ∨ (a = u ∧ b = v)

theorem extension_impose_iff {base candidate : DAG n} {fixed : Orientations n}
    {u v : Fin n} :
    Extension base (impose fixed u v) candidate ↔
      Extension base fixed candidate ∧ candidate.edge u v = true := by
  constructor
  · intro extension
    exact ⟨⟨extension.skeleton, extension.colliders,
      fun a b oriented => extension.oriented a b (.inl oriented)⟩,
      extension.oriented u v (.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨extension, added⟩
    refine ⟨extension.skeleton, extension.colliders, ?_⟩
    intro a b oriented
    rcases oriented with prior | ⟨rfl, rfl⟩
    · exact extension.oriented a b prior
    · exact added

theorem extension_after_split_iff {base candidate : DAG n} {fixed : Orientations n}
    {u v : Fin n} (contains : ContainsColliders base fixed) (rounds : Nat) :
    Extension base (iterate base rounds (impose fixed u v)) candidate ↔
      Extension base fixed candidate ∧ candidate.edge u v = true :=
  (extension_iff_after_iterations
    (fun _ _ _ h => ⟨.inl (contains _ _ _ h).1, .inl (contains _ _ _ h).2⟩)
    rounds).trans extension_impose_iff

inductive SplitTree (base : DAG n) : Orientations n → Type
  | leaf {fixed} : SplitTree base fixed
  | split {fixed} (u v : Fin n) (forwardRounds reverseRounds : Nat)
      (edge : Unoriented base fixed u v) (contains : ContainsColliders base fixed)
      (forward : SplitTree base (iterate base forwardRounds (impose fixed u v)))
      (reverse : SplitTree base (iterate base reverseRounds (impose fixed v u))) :
      SplitTree base fixed

def SplitTree.leaves {base : DAG n} {fixed : Orientations n} :
    SplitTree base fixed → List (Orientations n)
  | .leaf => [fixed]
  | .split _ _ _ _ _ _ left right => left.leaves ++ right.leaves

noncomputable def membershipCount (base candidate : DAG n) (leaves : List (Orientations n)) :
    Nat := open Classical in leaves.countP fun fixed => decide (Extension base fixed candidate)

open Classical in
/-- A compatible DAG occurs in exactly one leaf occurrence, including
when the same leaf expression might be encountered at different places
in the tree. An incompatible DAG occurs in none. -/
theorem SplitTree.membership_count {base candidate : DAG n} {fixed : Orientations n}
    (tree : SplitTree base fixed) :
    membershipCount base candidate tree.leaves =
      (if Extension base fixed candidate then 1 else 0) := by
  classical
  induction tree with
  | @leaf fixed =>
    by_cases extension : Extension base fixed candidate <;> simp [membershipCount, leaves, extension]
  | @split fixed u v forwardRounds reverseRounds edge contains forward reverse ihF ihR =>
    have append : membershipCount base candidate (forward.leaves ++ reverse.leaves) =
        membershipCount base candidate forward.leaves +
          membershipCount base candidate reverse.leaves := by
      simp only [membershipCount, List.countP_append]
    rw [leaves, append, ihF, ihR, extension_after_split_iff contains forwardRounds,
      extension_after_split_iff contains reverseRounds]
    by_cases extension : Extension base fixed candidate
    · rcases (extension.skeleton u v).mp edge.1 with uv | vu
      · have absent : candidate.edge v u ≠ true := fun vu =>
          candidate.no_directed_cycle u (.extend (.single uv) vu)
        simp [extension, uv, absent]
      · have absent : candidate.edge u v ≠ true := fun uv =>
          candidate.no_directed_cycle v (.extend (.single vu) uv)
        simp [extension, vu, absent]
    · simp [extension]

end
end OpenCausalScience.Papers.GuoPerkovic2021.IDGraphsPartition
