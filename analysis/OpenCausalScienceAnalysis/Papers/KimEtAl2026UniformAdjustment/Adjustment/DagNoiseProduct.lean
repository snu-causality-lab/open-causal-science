import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.FullDagRouting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Independent noise coordinates remain a product after grouping at their full
DAG sites. Each observed local noise stays with its variable and each shared
root stays with its selected hidden apex. If the original finite masses are
probabilities, this equality is the factorization of the same mass over the
new site tuples.
-/

namespace NPAdjustment.FullDagRouting

open CtfLean.WorldTerms
open scoped BigOperators Classical

variable {Full Root : Type} {vis : Full → Prop} {g : Graph Full}
variable {Noise : Full → Type} {RootValue : Root → Type}

def sourceNoise (state : CanonicalState vis Noise RootValue) :
    (q : Token vis Root) → Message vis Noise RootValue q
  | .inl o => state.1 o
  | .inr r => state.2 r

/-- Read the appropriate slot of the noise tuple at this one DAG site. -/
noncomputable def readSiteNoise (d : Routes g vis Root) (x : Full)
    (localNoise : FullNoise d Noise RootValue x) :
    (q : Token vis Root) → source d q = x → Message vis Noise RootValue q
  | .inl o, h =>
      have same : o.val = x := h
      have hx : vis x := same ▸ o.property
      cast (congrArg Noise same.symm) (cast (fullNoise_visible d x hx) localNoise)
  | .inr r, h =>
      have same : d.apex r = x := h
      have hx : ¬ vis x := same ▸ d.apex_hidden r
      (cast (fullNoise_hidden d x hx) localNoise) ⟨r, same⟩

theorem readSiteNoise_group (d : Routes g vis Root)
    (state : CanonicalState vis Noise RootValue) (x : Full)
    (q : Token vis Root) (h : source d q = x) :
    readSiteNoise d x (groupNoise d state x) q h = sourceNoise state q := by
  cases q with
  | inl o =>
      change o.val = x at h
      subst x
      exact groupNoise_visible d state o.val o.property
  | inr r =>
      exact groupNoise_hidden d state x (show ¬ vis x from h ▸ d.apex_hidden r) ⟨r, h⟩

variable [Fintype Full] [DecidableEq Full] [Fintype Root] [Fintype (Obs vis)]
variable {Weight : Type} [CommMonoid Weight]

noncomputable def fullNoiseWeight (d : Routes g vis Root)
    (weight : (q : Token vis Root) → Message vis Noise RootValue q → Weight)
    (x : Full) (localNoise : FullNoise d Noise RootValue x) : Weight :=
  ∏ q : {q : Token vis Root // source d q = x},
    weight q.val (readSiteNoise d x localNoise q.val q.property)

/-- Exact equality of canonical product weights and the product of local full-DAG tuple weights. -/
theorem productWeights_group (d : Routes g vis Root)
    (weight : (q : Token vis Root) → Message vis Noise RootValue q → Weight)
    (state : CanonicalState vis Noise RootValue) :
    (∏ x, fullNoiseWeight d weight x (groupNoise d state x)) =
      ∏ q, weight q (sourceNoise state q) := by
  calc
    _ = ∏ x, ∏ q : {q : Token vis Root // source d q = x},
          weight q.val (sourceNoise state q.val) := by
        unfold fullNoiseWeight
        apply Finset.prod_congr rfl
        intro x _
        apply Finset.prod_congr rfl
        intro q _
        rw [readSiteNoise_group]
    _ = _ := Fintype.prod_fiberwise (source d) (fun q => weight q (sourceNoise state q))

#print axioms readSiteNoise_group
#print axioms productWeights_group

end NPAdjustment.FullDagRouting
