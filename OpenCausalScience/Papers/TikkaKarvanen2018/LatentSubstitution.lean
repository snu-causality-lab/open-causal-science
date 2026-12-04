module
public import OpenCausalScience.Papers.TianPearl2003.AncestralMarginal

/-! Directed latent projection by substituting structural equations.
For Tikka and Karvanen (2018), Theorem 9, the no-new-directed-edge
premise lets the substituted mechanisms use the induced skeleton's
directed parents. The original unit law is kept fixed. -/

namespace OpenCausalScience.Papers.TikkaKarvanen2018.LatentSubstitution

open TianPearl2003.AncestralMarginal (Setting evaluate mass readsOnly)

@[expose] public section

variable {n : Nat} {Ω : Type}

/-- A directed path whose interior vertices are removed. -/
inductive LatentArrow (G : DAG n) (keep : Fin n → Bool) : Fin n → Fin n → Prop
  | direct {u v} : G.edge u v = true → LatentArrow G keep u v
  | through {u w v} : LatentArrow G keep u w → keep w = false →
      G.edge w v = true → LatentArrow G keep u v

def induced (G : DAG n) (keep : Fin n → Bool) : DAG n where
  edge u v := (G.edge u v && keep u) && keep v
  rank := G.rank
  edge_increases u v h := G.edge_increases u v
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- Read retained parents from the supplied response row and substitute
the equation of every removed parent. -/
def substitute (G : DAG n) (keep : Fin n → Bool)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (unit : Ω)
    (row : Fin n → Bool) (v : Fin n) : Bool :=
  mechanism unit v (fun u =>
    if _parent : G.edge u v = true then
      if keep u then row u else substitute G keep mechanism unit row u
    else false)
termination_by G.rank v
decreasing_by exact G.edge_increases _ _ _parent

theorem substitute_congr (G : DAG n) (keep : Fin n → Bool)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (unit : Ω)
    (first second : Fin n → Bool) (v : Fin n)
    (agree : ∀ u, keep u = true → LatentArrow G keep u v → first u = second u) :
    substitute G keep mechanism unit first v = substitute G keep mechanism unit second v := by
  induction h : G.rank v using Nat.strongRecOn generalizing v with
  | ind r ih =>
    rw [substitute, substitute]
    apply congrArg (mechanism unit v)
    funext u
    by_cases parent : G.edge u v = true
    · rw [dite_eq_left parent, dite_eq_left parent]
      cases retained : keep u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (G.rank u) (h ▸ G.edge_increases _ _ parent) u
          (fun w kept path => agree w kept (.through path retained parent)) rfl
      · simpa only [retained, ↓reduceIte] using agree u retained (.direct parent)
    · rw [dite_eq_right parent, dite_eq_right parent]

private theorem substitute_original (G : DAG n) (keep : Fin n → Bool)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (unit : Ω)
    (fixed : Setting n) (onlyRetained : ∀ u, keep u = false → fixed u = none)
    (v : Fin n) (free : fixed v = none) :
    substitute G keep mechanism unit (evaluate G mechanism unit fixed) v =
      evaluate G mechanism unit fixed v := by
  induction h : G.rank v using Nat.strongRecOn generalizing v with
  | ind r ih =>
    rw [substitute, evaluate, free]
    apply congrArg (mechanism unit v)
    funext u
    by_cases parent : G.edge u v = true
    · rw [dite_eq_left parent, dite_eq_left parent]
      cases retained : keep u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (G.rank u) (h ▸ G.edge_increases _ _ parent) u
          (onlyRetained u retained) rfl
      · rfl
    · rw [dite_eq_right parent, dite_eq_right parent]

def substituted (G : DAG n) (keep : Fin n → Bool)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool)
    (unit : Ω) (v : Fin n) (row : Fin n → Bool) : Bool :=
  substitute G keep mechanism unit row v

/-- If no directed latent shortcut adds a new edge, evaluating the
induced model with the substituted equations preserves every retained
response under every retained intervention. -/
theorem substituted_response (G : DAG n) (keep : Fin n → Bool)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (unit : Ω)
    (fixed : Setting n) (onlyRetained : ∀ u, keep u = false → fixed u = none)
    (noNewArrows : ∀ u v, keep u = true → keep v = true →
      LatentArrow G keep u v → G.edge u v = true)
    (v : Fin n) (retained : keep v = true) :
    evaluate (induced G keep) (substituted G keep mechanism) unit fixed v =
      evaluate G mechanism unit fixed v := by
  induction h : G.rank v using Nat.strongRecOn generalizing v with
  | ind r ih =>
    cases free : fixed v with
    | some value =>
      rw [evaluate, evaluate, free]
    | none =>
      conv => lhs; rw [evaluate, free]
      change substitute G keep mechanism unit _ v = _
      rw [← substitute_original G keep mechanism unit fixed onlyRetained v free]
      apply substitute_congr
      intro u kept path
      have arrow := noNewArrows u v kept retained path
      have inducedArrow : (induced G keep).edge u v = true := by
        simp [induced, kept, retained, arrow]
      rw [dite_eq_left inducedArrow]
      exact ih (G.rank u) (h ▸ G.edge_increases _ _ arrow) u kept rfl

/-- Equality of finite event masses includes both the observational
marginal and all interventions supported on the retained vertices. -/
theorem substituted_mass (G : DAG n) (keep : Fin n → Bool)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (atoms : List Ω) (weight : Ω → Rat)
    (fixed : Setting n) (onlyRetained : ∀ u, keep u = false → fixed u = none)
    (noNewArrows : ∀ u v, keep u = true → keep v = true →
      LatentArrow G keep u v → G.edge u v = true)
    (event : (Fin n → Bool) → Bool) (reads : readsOnly event keep) :
    mass atoms weight (fun unit => event (evaluate (induced G keep)
      (substituted G keep mechanism) unit fixed)) =
    mass atoms weight (fun unit => event (evaluate G mechanism unit fixed)) := by
  apply congrArg (mass atoms weight)
  funext unit
  exact reads _ _ (substituted_response G keep mechanism unit fixed onlyRetained noNewArrows)

end
end OpenCausalScience.Papers.TikkaKarvanen2018.LatentSubstitution
