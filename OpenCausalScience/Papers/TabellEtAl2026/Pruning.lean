module
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Identification.SourceKernel
public import OpenCausalScience.Papers.TikkaKarvanen2018.LatentSubstitution

/-! # Pruning non-ancestors with multiple inputs

Tabell, Tikka and Karvanen (2026), Definition 6, Theorem 7 and Figure 2.
The graph test tracks each input's action and observation roles.
The finite SCM theorem proves the retained causal mass equality.
https://jmlr.org/papers/v27/25-1140.html
-/

namespace OpenCausalScience.Papers.TabellEtAl2026.Pruning

open Identification (SourceKernel)
open TianPearl2003.AncestralMarginal (Setting evaluate mass readsOnly)
open TikkaKarvanen2018.LatentSubstitution (induced)

@[expose] public section

variable {n : Nat} {Ω : Type}

def strictAncestors (G : MixedGraph n) (outcomes : Fin n → Bool) (v : Fin n) : Bool :=
  (G.ancestorVertices outcomes).any fun w => G.edge v false w true

def sourceGuard (G : MixedGraph n) (outcomes : Fin n → Bool)
    (sources : List (SourceKernel n)) : Bool :=
  sources.all fun source => source.rolesRetained (strictAncestors G outcomes)

theorem source_guard_iff (G : MixedGraph n) (outcomes : Fin n → Bool)
    (sources : List (SourceKernel n)) :
    sourceGuard G outcomes sources = true ↔
      ∀ source ∈ sources, ∀ v,
        source.interventions v = true ∨ source.conditioned v = true →
        ∃ w, G.edge v false w true = true ∧ G.AncestorOf outcomes w := by
  simp only [sourceGuard, List.all_eq_true, SourceKernel.rolesRetained,
    SourceKernel.inside_iff, Bool.or_eq_true_iff, strictAncestors, List.any_eq_true,
    G.mem_ancestorVertices_iff]
  constructor <;> intro h source member v role <;>
    obtain ⟨w, first, second⟩ := h source member v role <;>
    exact ⟨w, second, first⟩

def keepSetting (keep : Fin n → Bool) (fixed : Setting n) : Setting n :=
  fun v => if keep v then fixed v else none

/-- Restricting the structural equations and the intervention preserves each
retained response. The mask is parent-closed in the full DAG, including
hidden vertices needed by retained mechanisms. -/
theorem retained_response (G : DAG n) (keep : Fin n → Bool)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (unit : Ω) (fixed : Setting n)
    (v : Fin n) (kept : keep v = true) :
    evaluate (induced G keep) mechanism unit (keepSetting keep fixed) v =
      evaluate G mechanism unit fixed v := by
  induction h : G.rank v using Nat.strongRecOn generalizing v with
  | ind bound ih =>
    rw [evaluate, evaluate]
    simp only [keepSetting, kept, ↓reduceIte]
    cases fixed v with
    | some value => rfl
    | none =>
      apply congrArg (mechanism unit v)
      funext u
      by_cases parent : G.edge u v = true
      · have parentKept := ancestral u v parent kept
        have edge : (induced G keep).edge u v = true := by
          simp [induced, parent, parentKept, kept]
        rw [dite_eq_left edge, dite_eq_left parent]
        exact ih (G.rank u) (h ▸ G.edge_increases u v parent) u parentKept rfl
      · have noEdge : ¬ (induced G keep).edge u v = true := by simp [induced, parent]
        rw [dite_eq_right noEdge, dite_eq_right parent]

theorem retained_causal_mass (G : DAG n) (keep : Fin n → Bool)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (atoms : List Ω) (weight : Ω → Rat)
    (fixed : Setting n) (event : (Fin n → Bool) → Bool) (reads : readsOnly event keep) :
    mass atoms weight (fun unit => event (evaluate (induced G keep) mechanism unit
      (keepSetting keep fixed))) =
      mass atoms weight (fun unit => event (evaluate G mechanism unit fixed)) := by
  apply congrArg (mass atoms weight)
  funext unit
  exact reads _ _ (fun v kept => retained_response G keep ancestral mechanism unit fixed v kept)

/-- Equality of condition and joint event masses gives equality of the
retained conditional in each supported cell. -/
theorem retained_conditional_mass (G : DAG n) (keep : Fin n → Bool)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (atoms : List Ω) (weight : Ω → Rat)
    (fixed : Setting n) (event given : (Fin n → Bool) → Bool)
    (readsEvent : readsOnly event keep) (readsGiven : readsOnly given keep) :
    let original := fun unit => evaluate G mechanism unit fixed
    let reduced := fun unit => evaluate (induced G keep) mechanism unit (keepSetting keep fixed)
    mass atoms weight (fun unit => event (reduced unit) && given (reduced unit)) /
      mass atoms weight (fun unit => given (reduced unit)) =
    mass atoms weight (fun unit => event (original unit) && given (original unit)) /
      mass atoms weight (fun unit => given (original unit)) := by
  have readsJoint : readsOnly (fun row => event row && given row) keep := by
    intro a b agree
    change (event a && given a) = (event b && given b)
    rw [readsEvent a b agree, readsGiven a b agree]
  dsimp
  rw [retained_causal_mass G keep ancestral mechanism atoms weight fixed _ readsJoint,
    retained_causal_mass G keep ancestral mechanism atoms weight fixed _ readsGiven]

end
end OpenCausalScience.Papers.TabellEtAl2026.Pruning
