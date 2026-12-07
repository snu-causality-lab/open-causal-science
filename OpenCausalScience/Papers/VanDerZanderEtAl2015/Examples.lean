module
public import OpenCausalScience.Papers.VanDerZanderEtAl2015.ConditionalInstrument
public import OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery

/-! # The DAGs of Figure 1(B) and Section 3

[Van der Zander, Textor and Liśkiewicz (2015)](https://www.ijcai.org/proceedings/2015/457),
IJCAI 2015. Figure 1(B) ([p. 3243](https://www.ijcai.org/proceedings/2015/0457.pdf#page=1))
has the arrows `W → Z`, `W → U`, `U → X`, `U → Y`, `Z → X` and `X → Y` with `U` latent;
`Z` is a conditional instrument given `W` but not an instrument. The unnumbered DAG of
Section 3 ([p. 3245](https://www.ijcai.org/proceedings/2015/0457.pdf#page=3)) has the arrows
`Z₂ → W ← Z₁ → X → Y` and `X ← U → Y` with `U` latent; `Z₂` is a conditional instrument
given `W` but not an ancestral instrument. The d-separation facts are evaluated with the
executable query `DAG.dSeparated` and transferred by `dSeparated_false_iff_dConnected`.
-/

namespace OpenCausalScience.Papers.VanDerZanderEtAl2015.Examples

open OpenCausalScience
open OpenCausalScience.Moralization
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.VanDerZanderEtAl2015.ConditionalInstrument
open OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery

@[expose] public section

variable {n : Nat}

theorem given_eq_ofPredicate {G : DAG n} {W : Fin n → Prop} {f : Fin n → Bool}
    (same : ∀ v, W v ↔ f v = true) : given G W = Conditioning.ofPredicate G f := by
  classical
  unfold given
  congr 1
  funext v
  cases h : f v
  · exact decide_eq_false fun hw => absurd ((same v).mp hw) (by rw [h]; decide)
  · exact decide_eq_true ((same v).mpr h)

theorem dConnected_of_executable {G : DAG n} {x y : Fin n} {W : Fin n → Prop}
    {cond : List (Fin n)} (same : ∀ v, W v ↔ cond.contains v = true) (different : x ≠ y)
    (result : G.dSeparated x y cond = some false) : DConnected (given G W) x y := by
  rw [given_eq_ofPredicate same]
  exact (dSeparated_false_iff_dConnected G different).mp result

theorem not_dConnected_of_executable {G : DAG n} {x y : Fin n} {W : Fin n → Prop}
    {cond : List (Fin n)} (same : ∀ v, W v ↔ cond.contains v = true) (different : x ≠ y)
    (result : G.dSeparated x y cond = some true) : ¬ DConnected (given G W) x y := by
  rw [given_eq_ofPredicate same]
  intro connected
  rw [(dSeparated_false_iff_dConnected G different).mpr connected] at result
  cases result

theorem ancestor_of_closed {G : DAG n} {S : Fin n → Prop}
    (closed : ∀ a b, G.edge a b = true → S b → S a) {u v : Fin n}
    (anc : Ancestor G u v) (hv : S v) : S u := by
  rcases anc with rfl | walk
  · exact hv
  · induction walk with
    | single edge => exact closed _ _ edge hv
    | extend _ edge ih => exact ih (closed _ _ edge hv)

theorem not_ancestor_of_rank {G : DAG n} {u v : Fin n} (different : u ≠ v)
    (rank : G.rank v ≤ G.rank u) : ¬ Ancestor G u v := by
  rintro (same | walk)
  · exact different same
  · exact absurd (G.rank_lt_of_directedWalk walk) (by omega)

/-! ## Figure 1(B) -/

namespace Figure1

def w : Fin 5 := 0
def z : Fin 5 := 1
def u : Fin 5 := 2
def x : Fin 5 := 3
def y : Fin 5 := 4

def arrows (a b : Fin 5) : Bool :=
  (a == w && b == z) || (a == w && b == u) || (a == u && b == x) || (a == u && b == y) ||
    (a == z && b == x) || (a == x && b == y)

def graph : DAG 5 where
  edge := arrows
  rank v := v.val
  edge_increases := by decide

/-- `U` is latent. -/
def measured (v : Fin 5) : Prop := v ≠ u

/-- `Z` is an ancestral, hence conditional, instrument for `X → Y` given `W`. -/
theorem z_instrument_given_w : IsAncestralInstrument graph measured x y z (· = w) where
  conditional :=
    { arrow := by decide
      ne_treatment := by decide
      measured_covariates := by
        rintro v rfl
        exact (by decide : w ≠ u)
      correlated := dConnected_of_executable (cond := [w]) (by decide) (by decide) (by decide)
      separated := not_dConnected_of_executable (cond := [w]) (by decide) (by decide) (by decide)
      nondescendant := by
        rintro v rfl
        exact not_ancestor_of_rank (by decide) (by decide) }
  ancestral := by
    rintro v rfl
    exact .inr (.inr (.single (by decide)))

/-- Without `W`, condition (b) fails: `Z ← W → U → Y` is open in `Gᶜ`. -/
theorem z_not_instrument : ¬ IsConditionalInstrument graph measured x y z (fun _ => False) :=
  fun inst => inst.separated
    (dConnected_of_executable (cond := []) (by decide) (by decide) (by decide))

end Figure1

/-! ## The DAG of Section 3 -/

namespace Section3

def z2 : Fin 6 := 0
def z1 : Fin 6 := 1
def w : Fin 6 := 2
def u : Fin 6 := 3
def x : Fin 6 := 4
def y : Fin 6 := 5

def arrows (a b : Fin 6) : Bool :=
  (a == z2 && b == w) || (a == z1 && b == w) || (a == z1 && b == x) || (a == u && b == x) ||
    (a == u && b == y) || (a == x && b == y)

def graph : DAG 6 where
  edge := arrows
  rank v := if v == y then 2 else if v == w || v == x then 1 else 0
  edge_increases := by decide

/-- `U` is latent. -/
def measured (v : Fin 6) : Prop := v ≠ u

/-- `Z₂` is a conditional instrument for `X → Y` given `W`. -/
theorem z2_conditional : IsConditionalInstrument graph measured x y z2 (· = w) where
  arrow := by decide
  ne_treatment := by decide
  measured_covariates := by
    rintro v rfl
    exact (by decide : w ≠ u)
  correlated := dConnected_of_executable (cond := [w]) (by decide) (by decide) (by decide)
  separated := not_dConnected_of_executable (cond := [w]) (by decide) (by decide) (by decide)
  nondescendant := by
    rintro v rfl
    exact not_ancestor_of_rank (by decide) (by decide)

private theorem parents_closed_y : ∀ a b : Fin 6, (graph.deleteArrow x y).edge a b = true →
    (b = y ∨ b = u) → (a = y ∨ a = u) := by
  decide

private theorem parents_closed_z2 : ∀ a b : Fin 6, (graph.deleteArrow x y).edge a b = true →
    b = z2 → a = z2 := by
  decide

/-- `Z₂` is not an ancestral instrument: the only measured non-descendant of `Y` among the
ancestors of `Y` or `Z₂` in `Gᶜ` is `Z₂` itself, and without covariates `Z₂` and `X` are
d-separated. -/
theorem z2_not_ancestral (W : Fin 6 → Prop) : ¬ IsAncestralInstrument graph measured x y z2 W := by
  intro inst
  have z2Out : ¬ W z2 := given_member_false.mp inst.conditional.correlated.2.1
  have empty : ∀ v, ¬ W v := by
    intro v hv
    rcases inst.ancestral v hv with anc | anc
    · rcases ancestor_of_closed (S := fun a => a = y ∨ a = u) parents_closed_y anc (.inl rfl)
        with same | same
      · exact inst.conditional.nondescendant v hv (same ▸ .inl rfl)
      · exact inst.conditional.measured_covariates v hv same
    · have same : v = z2 := ancestor_of_closed (S := fun a => a = z2) parents_closed_z2 anc rfl
      exact z2Out (same ▸ hv)
  have none : W = fun _ => False := funext fun v => propext ⟨empty v, False.elim⟩
  subst none
  exact not_dConnected_of_executable (cond := []) (by decide) (by decide) (by decide)
    inst.conditional.correlated

/-- The covariate `W` is an instrument without conditioning. This is the replacement made
in the proof of Theorem 3.4: on `X ← Z₁ → W ← Z₂` the collider `W` loses its activation when
`W` is dropped, and `W` becomes the instrument. -/
theorem w_instrument : IsAncestralInstrument graph measured x y w (fun _ => False) where
  conditional :=
    { arrow := by decide
      ne_treatment := by decide
      measured_covariates := fun _ h => h.elim
      correlated := dConnected_of_executable (cond := []) (by decide) (by decide) (by decide)
      separated := not_dConnected_of_executable (cond := []) (by decide) (by decide) (by decide)
      nondescendant := fun _ h => h.elim }
  ancestral := fun _ h => h.elim

/-- `Z₁` is the canonical instrument. -/
theorem z1_instrument : IsAncestralInstrument graph measured x y z1 (fun _ => False) where
  conditional :=
    { arrow := by decide
      ne_treatment := by decide
      measured_covariates := fun _ h => h.elim
      correlated := dConnected_of_executable (cond := []) (by decide) (by decide) (by decide)
      separated := not_dConnected_of_executable (cond := []) (by decide) (by decide) (by decide)
      nondescendant := fun _ h => h.elim }
  ancestral := fun _ h => h.elim

/-- Without conditioning, `Z₂` and `X` are d-separated while `Z₁` and `X` are d-connected. -/
theorem marginal_queries :
    graph.dSeparated x z2 [] = some true ∧ graph.dSeparated x z1 [] = some false := by
  decide

end Section3

end

end OpenCausalScience.Papers.VanDerZanderEtAl2015.Examples
