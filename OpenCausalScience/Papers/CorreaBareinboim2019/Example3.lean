module
public import OpenCausalScience.Papers.CorreaBareinboim2019.TransportStar
public import OpenCausalScience.Papers.TianPearl2003.IdentifyRecurrence

/-! # Example 3: transporting `P*(y | x, z)` on Figure 3

Correa and Bareinboim, IJCAI-19, Example 3, Figure 3(a–b), Equations
(20)–(24) and Algorithm 2 on page 5, and Equation (25) on page 6. The
target diagram `G*` has selection nodes pointing to `Z` and `A`, and only
`P*(x, a)` is observed in the target.

`transport_star_trace` replays lines 1–5 of Transport* on `G*`. Lemma 2
gives `A = {Y, X}` and `H = {A, D}`. Relative to `{Y, X, A}`, the graph
`G*[A ∪ H]` has the c*-components `(Y ‖ D)` and `(X, A ‖ ∅)`, and only the
second contains a vertex pointed to by a selection node. Its variables are
observed in the target.

Two exact rational models in the form of Equation (2) follow the diagrams
`G` and `G*`. They share the latent distribution and every kernel except
those of `Z` and `A`. In the source, `Z` reads the latent shared with `Y`. In the
target, `Z` reads only `C`, and `A` also reads `X`. In both models every
observed cell has positive probability. The theorems check Equations (20),
(22) and (24) and the decomposition of line 7 at every cell. Lemma 3 gives
`Q*[Y ‖ D] = Q[Y ‖ D]`. `transport_star_line_eight` instantiates the general
composition step, and `equation_25` derives the final formula. The
identification of `Q[Y ‖ D]` by Identify* in Equation (24) is checked in this
model only.
Sources:
https://www.ijcai.org/proceedings/2019/0230.pdf#page=5
https://www.ijcai.org/proceedings/2019/0230.pdf#page=6
-/

namespace OpenCausalScience.Papers.CorreaBareinboim2019.Example3

open Probability.FiniteMass (mass)
open Probability.FiniteSummation
open CStarFactor TransportStar
open TianPearl2003.IdentifyRecurrence

@[expose] public section

abbrev c : Fin 7 := 0
abbrev z : Fin 7 := 1
abbrev d : Fin 7 := 2
abbrev f : Fin 7 := 3
abbrev x : Fin 7 := 4
abbrev a : Fin 7 := 5
abbrev y : Fin 7 := 6

def vertices : Vertices 7 := [c, z, d, f, x, a, y]

/-- `G*` without its selection nodes. The directed edges are C → Z, Z → D,
Z → F, D → Y, X → Y, X → A and A → Y, with F ↔ D and X ↔ A. -/
def markedEdge (u : Fin 7) (atU : Bool) (v : Fin 7) (atV : Bool) : Bool :=
  match u.val, v.val with
  | 4, 5 => atV
  | 5, 4 => atU
  | 0, 1 | 1, 2 | 1, 3 | 2, 6 | 4, 6 | 5, 6 => !atU && atV
  | 1, 0 | 2, 1 | 3, 1 | 6, 2 | 6, 4 | 6, 5 => atU && !atV
  | 2, 3 | 3, 2 => atU && atV
  | _, _ => false

def targetGraph : MixedGraph 7 where
  edge := markedEdge
  symmetric := by decide +kernel
  loop_free := by decide +kernel
  no_arrow_of_undirected := by
    intro u v _ _ undirected
    have none : ∀ a b, markedEdge a false b false = false := by decide +kernel
    rw [none] at undirected
    contradiction

/-- The vertices pointed to by selection nodes in `G*`. -/
def pointed : Vertices 7 := [z, a]

/-- The variables observed in the target. -/
def available : Vertices 7 := [x, a]

/-- Adjacency after deleting the edges out of `relative`. -/
def linked (relative : Vertices 7) (u v : Fin 7) : Bool :=
  (targetGraph.edge u false v true && !relative.contains u) ||
    (targetGraph.edge v false u true && !relative.contains v) || targetGraph.edge u true v true

/-- Definition 2: the vertices of `current` connected to `vertex` by a path in
`G*[current]` with the edges out of `relative` deleted. -/
def component (current relative : Vertices 7) (vertex : Fin 7) : Vertices 7 :=
  let visited := close (linked relative) current (current.filter (· == vertex)) current.length
  current.filter visited.contains

/-- Lemma 2 and lines 1–5 of Algorithm 2. -/
theorem transport_star_trace :
    ancestors targetGraph vertices [y, x, z] = [c, z, d, x, a, y] ∧
      component [c, z, d, x, a, y] [x, z] y = [d, x, a, y] ∧
      component [c, z, d, x, a, y] [x, z] z = [c, z] ∧
      component [d, x, a, y] [x, a, y] y = [d, y] ∧
      component [d, x, a, y] [x, a, y] x = [x, a] ∧
      [d, y].all (fun v => !pointed.contains v) = true ∧
      [x, a].any pointed.contains = true ∧ [x, a].all available.contains = true := by
  decide +kernel

/-- The latents of `Z ↔ Y`, `F ↔ D` and `X ↔ A`. -/
structure Latent where
  zy : Bool
  fd : Bool
  xa : Bool
  deriving DecidableEq

def latents : List Latent :=
  [false, true].flatMap fun zy => [false, true].flatMap fun fd =>
    [false, true].map fun xa => ⟨zy, fd, xa⟩

def bern (p : Rat) (b : Bool) : Rat := if b then p else 1 - p

def count (b : Bool) : Rat := if b then 1 else 0

/-- Source kernels. `Z` reads `C` and the latent shared with `Y`. `A` reads the
latent shared with `X`. `Y` reads `D`, `X`, `A` and the latent shared with `Z`. -/
def sourceKernel (i : Fin 7) (v : Assignment 7) (u : Latent) : Rat :=
  match i.val with
  | 0 => bern (1/4) (v c)
  | 1 => bern (if v c then (if u.zy then 4/5 else 1/2) else (if u.zy then 2/3 else 1/5)) (v z)
  | 2 => bern (if v z then (if u.fd then 5/6 else 2/3) else (if u.fd then 1/2 else 1/4)) (v d)
  | 3 => bern (if v z && u.fd then 3/4 else 1/3) (v f)
  | 4 => bern (if u.xa then 3/4 else 1/3) (v x)
  | 5 => bern (if u.xa then 2/3 else 1/4) (v a)
  | _ => bern ((1 + 2 * count (v d) + count (v x) + count (v a && u.zy)) / 6) (v y)

/-- Target kernels. `Z` reads only `C`, and `A` reads `X` and the latent shared
with `X`. The latent of `Z ↔ Y` is read only by `Y`. -/
def targetKernel (i : Fin 7) (v : Assignment 7) (u : Latent) : Rat :=
  match i.val with
  | 1 => bern (if v c then 3/5 else 1/4) (v z)
  | 5 => bern (if v x then (if u.xa then 5/6 else 3/5) else (if u.xa then 1/2 else 1/5)) (v a)
  | _ => sourceKernel i v u

/-- The three latents are independent in both domains. -/
def latentWeight (u : Latent) : Rat := bern (1/3) u.zy * bern (1/2) u.fd * bern (2/5) u.xa

def source : Model 7 Latent := ⟨latents, latentWeight, sourceKernel⟩

def target : Model 7 Latent := ⟨latents, latentWeight, targetKernel⟩

/-- The probability of the values of `S` in `v`, summing the joint over the
other vertices. -/
def marginal (M : Model 7 Latent) (S : Vertices 7) (v : Assignment 7) : Rat :=
  sumOver (completions (vertices.filter fun u => !S.contains u) v) M.joint

def conditional (M : Model 7 Latent) (S T : Vertices 7) (v : Assignment 7) : Rat :=
  marginal M (S ++ T) v / marginal M T v

def assign (cv zv dv fv xv av yv : Bool) : Assignment 7 := fun u =>
  match u.val with
  | 0 => cv | 1 => zv | 2 => dv | 3 => fv | 4 => xv | 5 => av | _ => yv

theorem joints_normalized :
    marginal source [] (assign false false false false false false false) = 1 ∧
      marginal target [] (assign false false false false false false false) = 1 := by
  decide +kernel

/-- Every one of the 128 observed cells has positive probability in both
domains. -/
theorem joints_positive :
    (completions vertices (assign false false false false false false false)).all
      (fun v => decide (0 < source.joint v) && decide (0 < target.joint v)) = true := by
  decide +kernel

/-- The expression of Equation (24), computed from the source joint. -/
def equation24 (yv xv av zv : Bool) : Rat :=
  sumOver [false, true] fun dv => conditional source [d] [z] (assign false zv dv false false false false) *
    sumOver [false, true] fun zv' =>
      conditional source [y] [x, z, d, a] (assign false zv' dv false xv av yv) *
        marginal source [z] (assign false zv' false false false false false)

theorem source_z_margin (zv : Bool) :
    marginal source [z] (assign false zv false false false false false) =
      if zv then 5/12 else 7/12 := by
  cases zv <;> decide +kernel

theorem source_d_given_z (zv dv : Bool) :
    conditional source [d] [z] (assign false zv dv false false false false) =
      if zv then (if dv then 3/4 else 1/4) else (if dv then 3/8 else 5/8) := by
  cases zv <;> cases dv <;> decide +kernel

/-- Equation (24): Identify*'s expression for `Q[Y ‖ D]` in this source model. -/
theorem equation_24 (yv xv av zv : Bool) :
    source.factor [y] [d] (assign false zv false false xv av yv) = equation24 yv xv av zv := by
  simp only [equation24, source_z_margin, source_d_given_z]
  cases yv <;> cases xv <;> cases av <;> cases zv <;> decide +kernel

/-- Lemma 3 for `(Y ‖ D)`: no selection node points to `Y` or `D`. -/
theorem factor_y_invariant (v : Assignment 7) : target.factor [y] [d] v = source.factor [y] [d] v :=
  c_star_invariance source target [y] [d] id id sourceKernel (fun _ _ _ _ => rfl)
    (fun i member _ _ => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl <;> rfl)
    latents (by decide) (fun _ inside => inside) (fun _ inside => inside) (fun _ _ => rfl) v

/-- Equation (20): Lemma 2 in the target. -/
theorem target_lemma_two (xv zv yv : Bool) :
    conditional target [y] [x, z] (assign false zv false false xv false yv) =
      target.factor [y, x] [a, d] (assign false zv false false xv false yv) /
        sumOver [false, true] fun value =>
          target.factor [y, x] [a, d] (assign false zv false false xv false value) := by
  cases xv <;> cases zv <;> cases yv <;> decide +kernel

/-- Line 7 before substitution: the sum over the values of `W ∩ H = {A}`. -/
theorem target_decomposition (xv zv yv : Bool) :
    target.factor [y, x] [a, d] (assign false zv false false xv false yv) =
      sumOver [false, true] fun av => target.factor [x, a] [] (assign false zv false false xv av yv) *
        productOver [([y], [d])] fun component =>
          target.factor component.1 component.2 (assign false zv false false xv av yv) := by
  cases xv <;> cases zv <;> cases yv <;> decide +kernel

/-- Equation (22): Lemma 4 for `(X, A ‖ ∅)`. -/
theorem target_lemma_four (xv zv yv av : Bool) :
    target.factor [x, a] [] (assign false zv false false xv av yv) =
      marginal target [x, a] (assign false false false false xv av false) := by
  cases xv <;> cases zv <;> cases yv <;> cases av <;> decide +kernel

/-- Line 8 of Transport* in these two models, from `transport_star_cell`. -/
theorem transport_star_line_eight (xv zv yv : Bool) :
    conditional target [y] [x, z] (assign false zv false false xv false yv) =
      sumOver [false, true] (fun av =>
          marginal target [x, a] (assign false false false false xv av false) *
            equation24 yv xv av zv) /
        sumOver [false, true] fun value => sumOver [false, true] fun av =>
          marginal target [x, a] (assign false false false false xv av false) *
            equation24 value xv av zv := by
  have composed := transport_star_cell source target [false, true]
    (fun value => conditional target [y] [x, z] (assign false zv false false xv false value))
    (fun value => target.factor [y, x] [a, d] (assign false zv false false xv false value))
    (target_lemma_two xv zv) [false, true]
    (fun av => target.factor [x, a] [] (assign false zv false false xv av false)) [([y], [d])]
    (fun value av => assign false zv false false xv av value)
    (fun value => by
      rw [target_decomposition xv zv value]
      exact sum_congr _ _ _ fun av _ => by rw [target_lemma_four xv zv value av,
        target_lemma_four xv zv false av])
    (fun av => marginal target [x, a] (assign false false false false xv av false))
    (fun av _ => target_lemma_four xv zv false av) id id sourceKernel
    (fun _ _ _ _ _ _ => rfl)
    (fun component member i inside _ _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at inside
      rcases inside with rfl | rfl <;> rfl)
    latents (by decide) (fun _ inside => inside) (fun _ inside => inside) (fun _ _ => rfl)
    (fun _ v => equation24 (v y) (v x) (v a) (v z))
    (fun component member value av => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      exact equation_24 value xv av zv) yv
  simp only [productOver, List.foldr, Rat.mul_one] at composed
  exact composed

theorem equation24_normalized (xv av zv : Bool) :
    sumOver [false, true] (fun yv => equation24 yv xv av zv) = 1 := by
  rw [← sum_congr [false, true] _ _ fun yv _ => equation_24 yv xv av zv]
  cases xv <;> cases av <;> cases zv <;> decide +kernel

/-- `P*(a | x)` from the target margin on `{X, A}`. -/
def targetAGivenX (xv av : Bool) : Rat :=
  marginal target [x, a] (assign false false false false xv av false) /
    marginal target [x] (assign false false false false xv false false)

theorem target_x_margin (xv : Bool) :
    sumOver [false, true] (fun av => marginal target [x, a] (assign false false false false xv av false)) =
      marginal target [x] (assign false false false false xv false false) := by
  cases xv <;> decide +kernel

/-- Equation (25). -/
theorem equation_25 (xv zv yv : Bool) :
    conditional target [y] [x, z] (assign false zv false false xv false yv) =
      sumOver [false, true] fun av => targetAGivenX xv av * equation24 yv xv av zv := by
  rw [transport_star_line_eight xv zv yv,
    normalized_mixture [false, true] [false, true]
      (fun av => marginal target [x, a] (assign false false false false xv av false))
      (fun value av => equation24 value xv av zv)
      (fun av _ => equation24_normalized xv av zv) yv,
    target_x_margin xv]
  rfl

end

end OpenCausalScience.Papers.CorreaBareinboim2019.Example3
