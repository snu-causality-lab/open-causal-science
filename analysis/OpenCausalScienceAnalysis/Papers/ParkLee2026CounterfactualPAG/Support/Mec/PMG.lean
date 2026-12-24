import MecLean.Common.Graph

set_option linter.unusedSectionVars false

/-!
# Path, visibility and pc-component notions on partial mixed graphs

Shared by both papers: the SCB paper (Defs. 3, 5–7, Thm. 2) and the counterfactual paper
(pc-components and regions of Section 3.2).

* Paths are vertex lists.  `UPPD Q S x y p`: `p` is an uncovered proper possibly directed path
  from `x` to `y` with respect to `S` (only its first vertex is in `S`).
* `Relevant Q a a' b' b` (Def. 3): edge `a *–* a'` is relevant to edge `b' *–* b`, i.e. some
  uncovered path `a *–o a' o–o ⋯ o–o b' o–* b` with at least three vertices exists.
* `Thm2Cond Q y S`: the graphical condition of Thm. 2.
* `Visible Q a b`: the graphical criterion of visibility (Appendix B, Lemma `lem: visible`;
  Zhang 2008), used as the definition.  Collider paths are encoded as walks through
  bidirected edges among the parents of `b`; a walk can be shortened to a path with the same
  properties.
* `PCRel Q H t w` (Def. 5): `t` and `w` lie in `H` and are joined by a collider path in `Q[H]`
  without visible edges (visibility evaluated in `Q`).
* `terrWritten`, `terrCorrected`: the vertex set `H` of Def. 6 as published,
  `Q[PossAn(Y)_Q \ X]`, and as corrected in review item A-4, `Q[PossAn(Y)_{Q \ X}]`.
* `IsUCT`, `IsMUCT`, `border` (Defs. 6–7).
-/

open Finset

namespace Mec

variable {n : ℕ}

namespace PMGPath

variable (Q : PMG n)

/-- Distinct vertices, consecutive ones adjacent. -/
def IsPath (p : List (Fin n)) : Prop := p.Nodup ∧ p.IsChain (fun a b => Q.adj a b = true)

/-- No two vertices at distance two are adjacent. -/
def uncovered : List (Fin n) → Bool
  | a :: b :: c :: r => !Q.adj a c && uncovered (b :: c :: r)
  | _ => true

/-- An uncovered proper possibly directed path from `x` to `y` with respect to `S`. -/
def UPPD (S : Finset (Fin n)) (x y : Fin n) (p : List (Fin n)) : Prop :=
  IsPath Q p ∧ p.head? = some x ∧ p.getLast? = some y ∧
    p.IsChain (fun a b => Q.possDir a b = true) ∧ (∀ v ∈ p.tail, v ∉ S) ∧ uncovered Q p = true

/-- Def. 3: `a *–* a'` is relevant to `b' *–* b`. -/
def Relevant (a a' b' b : Fin n) : Prop :=
  ∃ mid : List (Fin n), mid.head? = some a' ∧ mid.getLast? = some b' ∧
    IsPath Q (a :: mid ++ [b]) ∧ uncovered Q (a :: mid ++ [b]) = true ∧
    Q.m a a' = some .circle ∧ Q.m b b' = some .circle ∧
    mid.IsChain (fun u v => Q.circEdge u v = true)

/-- The graphical condition of Thm. 2. -/
def Thm2Cond (y : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∃ px pz : List (Fin n), UPPD Q S x y px ∧ UPPD Q S z y pz ∧
    ∀ x' z', px[1]? = some x' → pz[1]? = some z' → ¬ Relevant Q x x' z' z

end PMGPath

namespace PMGVis

variable (Q : PMG n)

/-- Bidirected edge. -/
def biE (s t : Fin n) : Bool := decide (Q.m s t = some .arrow ∧ Q.m t s = some .arrow)

/-- Visibility of `a → b` by the graphical criterion. -/
def Visible (a b : Fin n) : Prop :=
  Q.dirEdge a b = true ∧ ∃ c, c ≠ b ∧ Q.adj c b = false ∧
    (Q.m c a = some .arrow ∨
      ∃ v w, Q.m c v = some .arrow ∧ Q.dirEdge v b = true ∧
        Reach (biE Q) (Finset.univ.filter (fun t => Q.dirEdge t b = false)) v w ∧
        biE Q w a = true)

instance (a b : Fin n) : Decidable (Visible Q a b) := by unfold Visible; infer_instance

/-- An edge that is not a visible directed edge in either direction. -/
def InvisEdge (a b : Fin n) : Prop := Q.adj a b = true ∧ ¬ Visible Q a b ∧ ¬ Visible Q b a

instance (a b : Fin n) : Decidable (InvisEdge Q a b) := by unfold InvisEdge; infer_instance

/-- Def. 5 inside the vertex set `H`. -/
def PCRel (H : Finset (Fin n)) (t w : Fin n) : Prop :=
  t ∈ H ∧ w ∈ H ∧ (t = w ∨ InvisEdge Q t w ∨
    ∃ v₁ v₂, v₁ ∈ H ∧ InvisEdge Q t v₁ ∧ Q.m t v₁ = some .arrow ∧
      Reach (biE Q) (Finset.univ \ H) v₁ v₂ ∧ InvisEdge Q w v₂ ∧ Q.m w v₂ = some .arrow)

instance (H : Finset (Fin n)) (t w : Fin n) : Decidable (PCRel Q H t w) := by
  unfold PCRel; infer_instance

/-- Possibly directed reachability inside `H`. -/
def PossDeIn (H : Finset (Fin n)) (t w : Fin n) : Prop :=
  t ∈ H ∧ Reach Q.possDir (Finset.univ \ H) t w

instance (H : Finset (Fin n)) (t w : Fin n) : Decidable (PossDeIn Q H t w) := by
  unfold PossDeIn; infer_instance

/-- The vertex set of `H` in Def. 6 as published: `PossAn(Y)_Q \ X`. -/
def terrWritten (y : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ∉ S ∧ Q.PossAnc ∅ v y)

/-- The corrected vertex set (review item A-4): `PossAn(Y)_{Q \ X}`. -/
def terrCorrected (y : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ∉ S ∧ Q.PossAnc S v y)

/-- Def. 6: a UC-territory inside `H`. -/
def IsUCT (H : Finset (Fin n)) (y : Fin n) (T : Finset (Fin n)) : Prop :=
  T ⊆ H ∧ y ∈ T ∧ (∀ t ∈ T, ∀ w, PossDeIn Q H t w → w ∈ T) ∧
    (∀ t ∈ T, ∀ w, PCRel Q H t w → w ∈ T)

instance (H : Finset (Fin n)) (y : Fin n) (T : Finset (Fin n)) : Decidable (IsUCT Q H y T) := by
  unfold IsUCT; infer_instance

/-- Def. 6: a minimal UC-territory. -/
def IsMUCT (H : Finset (Fin n)) (y : Fin n) (T : Finset (Fin n)) : Prop :=
  IsUCT Q H y T ∧ ∀ T' ∈ T.powerset, T' ≠ T → ¬ IsUCT Q H y T'

instance (H : Finset (Fin n)) (y : Fin n) (T : Finset (Fin n)) : Decidable (IsMUCT Q H y T) := by
  unfold IsMUCT; infer_instance

/-- Def. 7: the interventional border `Pa(T)_Q \ T`. -/
def border (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ∉ T ∧ ∃ t ∈ T, Q.dirEdge v t = true)

end PMGVis

end Mec
