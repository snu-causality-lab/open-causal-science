module
public import OpenCausalScience.Papers.CorreaBareinboim2019.CStarFactor
public import OpenCausalScience.Papers.TianPearl2003.IdentifyRecurrence

/-! # Lemma 4 on the chain `K → Z → X`

Correa and Bareinboim, IJCAI-19, Lemma 4 and Equation (21). The lemma
takes disjoint `C, H` and a set `W` with `H ⊆ An(C)` in `G` after deleting
the edges out of `W`. It states `Q[C ‖ H] = ∑_{w \ c} P(w)` when `C ⊆ W`.

On the chain `K → Z → X` take `C = W = {X}`. No edge leaves `X`, and `K`
and `Z` are ancestors of `X`, so the condition holds for `H = {Z}` and for
`H = ∅`. The right side is `P(x)`, and `P(X = 1) = 1/2` in the Markovian
model below. With `H = {Z}` the argument of the factor is `k`, and the
factor equals `P(x | k)`: at `x = 1` it is `5/8` for `k = 1` and `3/8` for
`k = 0`. With `H = ∅` the factor equals `P(x | z)`: at `x = 1` it is `3/4`
for `z = 1` and `1/4` for `z = 0`. Example 3 applies the lemma to
`(X, A ‖ ∅)`, where `{X, A}` contains its own parents, and Equation (22)
holds there.
Source: https://www.ijcai.org/proceedings/2019/0230.pdf#page=5
-/

namespace OpenCausalScience.Papers.CorreaBareinboim2019.Lemma4

open Probability.FiniteSummation
open CStarFactor
open TianPearl2003.IdentifyRecurrence

@[expose] public section

abbrev k : Fin 3 := 0
abbrev z : Fin 3 := 1
abbrev x : Fin 3 := 2

/-- The chain `K → Z → X`. -/
def markedEdge (u : Fin 3) (atU : Bool) (v : Fin 3) (atV : Bool) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 2 => !atU && atV
  | 1, 0 | 2, 1 => atU && !atV
  | _, _ => false

def graph : MixedGraph 3 where
  edge := markedEdge
  symmetric := by decide +kernel
  loop_free := by decide +kernel
  no_arrow_of_undirected := by
    intro u v _ _ undirected
    have none : ∀ a b, markedEdge a false b false = false := by decide +kernel
    rw [none] at undirected
    contradiction

/-- No edge leaves `X`, and `K` and `Z` are ancestors of `X`. -/
theorem lemma_four_condition :
    [k, z, x].all (fun v => !graph.edge x false v true) = true ∧
      ancestors graph [k, z, x] [x] = [k, z, x] := by
  decide +kernel

def bern (p : Rat) (b : Bool) : Rat := if b then p else 1 - p

/-- A Markovian model on the chain. -/
def kernel (i : Fin 3) (v : Assignment 3) (_ : Unit) : Rat :=
  match i.val with
  | 0 => bern (1/2) (v k)
  | 1 => bern (if v k then 3/4 else 1/4) (v z)
  | _ => bern (if v z then 3/4 else 1/4) (v x)

def model : Model 3 Unit := ⟨[()], fun _ => 1, kernel⟩

def assign (kv zv xv : Bool) : Assignment 3 := fun u =>
  match u.val with
  | 0 => kv
  | 1 => zv
  | _ => xv

/-- `∑_{w \ c} P(w)` for `W = C = {X}`, that is `P(x)`. -/
def treatmentMargin (xv : Bool) : Rat :=
  sumOver (completions [k, z] (assign false false xv)) model.joint

/-- Both factors take two values at `x = 1`, while `P(X = 1) = 1/2`. -/
theorem lemma_four_fails :
    model.factor [x] [z] (assign true false true) = 5/8 ∧
      model.factor [x] [z] (assign false false true) = 3/8 ∧
      model.factor [x] [] (assign false true true) = 3/4 ∧
      model.factor [x] [] (assign false false true) = 1/4 ∧ treatmentMargin true = 1/2 := by
  decide +kernel

end

end OpenCausalScience.Papers.CorreaBareinboim2019.Lemma4
