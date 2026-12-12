module
public import OpenCausalScience.Papers.JaberEtAl2022.PagCalculus
public import OpenCausalScience.Papers.JaberEtAl2022.CidpExchange

/-! # Example 4: CIDP on Figure 5(a)

Jaber, Ribeiro, Zhang and Bareinboim, R-86 (May 2022), Example 4,
Figure 5 and Algorithm 2. The query is `P_{a,f}(y | b, e)`. The endpoint
marks are those of Figure 5(a). The drawing labels `E → Y` and `F → Y`
visible, and `B → Y` is invisible. Both labels agree with Zhang's
visibility condition. `G ◦→ E` and `G ◦→ F` are into the tails of the
first two edges, and `G` is not adjacent to `Y`. No edge is into `B`.

Phase I flips `A` to an observation. Phase II flips `E` to an action and
keeps `{A, B}` observed. Phase III removes the buckets `E, F, C, G` with
Proposition 2 and reaches the target `{A, B, Y}`. The source states that the
Rule 2 test for `{A, B}` fails "due to a bidirected edge between B and E".
In the manipulated graph `B` and `E` are not adjacent. The test fails
because the lower manipulation turns the invisible `B → Y` into `B ↔ Y`.

`example4_conditional_effect` derives the returned formula
`P(y | b, e, f)` for the query in every finite structural model satisfying
the two Rule 2 independences and the simplified identification of the
reduced joint stated in the source.
Source: https://causalai.net/r86.pdf#page=9
-/

namespace OpenCausalScience.Papers.JaberEtAl2022.Figure5

open Example3 (Mark)
open PagCalculus
open CidpExchange

@[expose] public section

inductive Vertex
  | a | b | c | e | f | g | y
  deriving DecidableEq, BEq

def vertices : List Vertex := [.a, .b, .c, .e, .f, .g, .y]

/-- One entry per edge of Figure 5(a). -/
def edge : Vertex → Vertex → Option (Mark × Mark)
  | .a, .b => some (.circle, .circle)
  | .b, .e | .b, .f | .c, .e | .f, .e | .g, .e | .g, .f => some (.circle, .arrow)
  | .b, .y | .e, .y | .f, .y => some (.tail, .arrow)
  | _, _ => none

def markAt (u v : Vertex) : Option Mark :=
  (edge u v).map Prod.fst <|> (edge v u).map Prod.snd

/-- The two edges labelled `v` in the drawing. -/
def visible (u v : Vertex) : Bool :=
  match u, v with
  | .e, .y | .y, .e | .f, .y | .y, .f => true
  | _, _ => false

def pag : MarkedGraph Vertex := ⟨vertices, markAt, visible⟩

/-- Each visible edge has a vertex not adjacent to `Y` with an edge into its
tail. No edge is into `B`, so neither clause of Zhang's condition holds for
`B → Y`. -/
theorem visibility_labels :
    (pag.arrowAt .e .g && !pag.adjacent .g .y) = true ∧
      (pag.arrowAt .f .g && !pag.adjacent .g .y) = true ∧
      vertices.all (fun v => !pag.arrowAt .b v) = true := by
  decide +kernel

/-- A bucket meets the possible ancestors without being contained in them. -/
def straddles (ancestral : List Vertex) (v : Vertex) : Bool :=
  let bucket := pag.bucket [v]
  bucket.any ancestral.contains && !bucket.all ancestral.contains

/-- Lines 1–7. The bucket `{A, B}` straddles `D`, Rule 2 moves `A` into the
evidence, and no bucket straddles the updated `D`. -/
theorem phase_one :
    (pag.induced [.b, .c, .e, .g, .y]).possibleAncestors [.y, .b, .e] = [.b, .c, .e, .g, .y] ∧
      pag.bucket [.a] = [.a, .b] ∧ straddles [.b, .c, .e, .g, .y] .a = true ∧
      pag.ruleTwoApplies [.f] [.a] [.y] [.b, .e] = true ∧
      (pag.induced [.a, .b, .c, .e, .g, .y]).possibleAncestors [.y, .a, .b, .e] =
        [.a, .b, .c, .e, .g, .y] ∧
      vertices.all (fun v => !straddles [.a, .b, .c, .e, .g, .y] v) = true := by
  decide +kernel

/-- Lines 8–9. Rule 2 moves `E` into the actions. The test for `{A, B}` fails
after that move, and also before it. -/
theorem phase_two :
    pag.bucket [.e] = [.e] ∧
      pag.ruleTwoApplies [.f] [.e] [.y] [.a, .b] = true ∧
      pag.ruleTwoApplies [.e, .f] [.a, .b] [.y] [] = false ∧
      pag.ruleTwoApplies [.f] [.a, .b] [.y] [.e] = false := by
  decide +kernel

/-- Retaining an evidence bucket at line 8 does not mean each member
fails its singleton Rule 2 test. This Figure 5 query succeeds at line 10. -/
theorem retained_bucket_and_exchangeable_member :
    pag.bucket [.a] = [.a, .b] ∧
      pag.ruleTwoApplies [.e, .f] [.a, .b] [.y] [] = false ∧
      pag.ruleTwoApplies [.e, .f] [.a] [.y] [.b] = true := by
  decide +kernel

/-- The failed test for `{A, B}` in `P_{\overline{E,F}\,\underline{A,B}}`.
The invisible edge `B → Y` has become `B ↔ Y`, which connects `B` and `Y`
given `{E, F}`, and `B` and `E` are not adjacent. The text prints the graph
as `P_{\overline{Z_1}\,\underline{Z_2}}`, that is `P_{\overline{E}\,\underline{A,B}}`.
There too `B ↔ Y` connects `B` and `Y` given `E`, and `B` and `E` are not
adjacent. Before `E` is moved, `B ◦→ E` is unchanged in
`P_{\overline{F}\,\underline{A,B}}`. -/
theorem phase_two_blocking_edge :
    (pag.manipulate [.e, .f] [.a, .b]).mark .b .y = some .arrow ∧
      (pag.manipulate [.e, .f] [.a, .b]).mark .y .b = some .arrow ∧
      (pag.manipulate [.e, .f] [.a, .b]).adjacent .b .e = false ∧
      (pag.manipulate [.e, .f] [.a, .b]).definitelyConnected [.b] [.y] [.e, .f] = true ∧
      (pag.manipulate [.e] [.a, .b]).adjacent .b .e = false ∧
      (pag.manipulate [.e] [.a, .b]).definitelyConnected [.b] [.y] [.e] = true ∧
      (pag.manipulate [.f] [.a, .b]).mark .b .e = some .circle ∧
      (pag.manipulate [.f] [.a, .b]).mark .e .b = some .arrow := by
  decide +kernel

/-- Line 10 calls Algorithm 1 for `P_{e,f}(y, a, b)`. Its `D` is the target
itself. Initially only the bucket `{E}` passes Proposition 2. Removing
`E, F, C, G` in turn reaches the target. -/
theorem phase_three :
    (pag.induced [.a, .b, .c, .g, .y]).possibleAncestors [.y, .a, .b] = [.a, .b, .y] ∧
      (pag.induced vertices).admissible [.e] = true ∧
      (pag.induced vertices).admissible [.c] = false ∧
      (pag.induced vertices).admissible [.f] = false ∧
      (pag.induced vertices).admissible [.g] = false ∧
      (pag.induced [.a, .b, .c, .f, .g, .y]).admissible [.f] = true ∧
      (pag.induced [.a, .b, .c, .g, .y]).admissible [.c] = true ∧
      (pag.induced [.a, .b, .g, .y]).admissible [.g] = true := by
  decide +kernel

/-- The conditioning variables in the denominators of the four quotients. -/
theorem phase_three_denominators :
    (pag.induced vertices).denominatorConditioning [.e] = [.a, .b, .c, .f, .g] ∧
      (pag.induced [.a, .b, .c, .f, .g, .y]).denominatorConditioning [.f] = [.a, .b, .c, .g] ∧
      (pag.induced [.a, .b, .c, .g, .y]).denominatorConditioning [.c] = [.a, .b, .g, .y] ∧
      (pag.induced [.a, .b, .g, .y]).denominatorConditioning [.g] = [.a, .b, .y] := by
  decide +kernel

/-- The region of a singleton in the induced graph, R-86 Definition 6. -/
def region (current : List Vertex) (v : Vertex) : List Vertex :=
  let graph := pag.induced current
  graph.bucket (graph.pcComponent [v])

/-- On the topology of Figure 5(a), the separate query `P_b(y | c)`
passes the bucket-straddling phase and retains `C` in the evidence.
For the resulting joint, Algorithm 1 splits off a region
`{C,E,F,G}`. Its call removes `Y` and then cannot remove the remaining
bucket `{A,B}` or split the target by regions. -/
theorem alternate_query_idp_failure_frame :
    let jointAncestors := [.c, .e, .f, .g, .y]
    let terminalTarget := [.c, .e, .f, .g]
    let terminalKernel := [.a, .b, .c, .e, .f, .g]
    (pag.induced (vertices.filter (· != .b))).possibleAncestors [.y, .c] = jointAncestors ∧
      vertices.all (fun v => !straddles jointAncestors v) = true ∧
      pag.ruleTwoApplies [.b] [.c] [.y] [] = false ∧
      pag.bucket [.a] = [.a, .b] ∧ pag.bucket [.y] = [.y] ∧
      pag.admissible [.a, .b] = false ∧
      region jointAncestors .c = terminalTarget ∧
      pag.admissible [.y] = true ∧
      (pag.induced terminalKernel).bucket [.a] = [.a, .b] ∧
      (pag.induced terminalKernel).admissible [.a, .b] = false ∧
      terminalTarget.all (fun v => region terminalTarget v == terminalTarget) = true := by
  decide +kernel

variable {n : Nat} {Ω : Type}

/-- No interventions. -/
def natural : TianPearl2003.AncestralMarginal.Setting n := fun _ => none

private theorem split_outcome (M : SCM n Ω) (fixed : TianPearl2003.AncestralMarginal.Setting n)
    (y : Fin n) (event : (Fin n → Bool) → Bool) :
    ([false, true].map fun value =>
      M.regimeMass fixed (fun v => decide (v y = value) && event v)).sum =
      M.regimeMass fixed event := by
  have cells := Probability.FiniteMass.sum_masses_of_partition [false, true] (by decide)
    M.atoms M.weight (fun unit => M.values fixed unit y)
    (fun unit _ => by cases M.values fixed unit y <;> simp)
    (fun unit => event (M.values fixed unit))
  rw [← show Probability.FiniteMass.mass M.atoms M.weight (fun unit => event (M.values fixed unit)) =
    M.regimeMass fixed event from rfl, ← cells]
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  unfold SCM.regimeMass
  apply congrArg
  funext unit
  exact Bool.and_comm _ _

/-- The observational conditional `P(y | b, e, f)`. -/
def outcomeKernel (M : SCM n Ω) (b e f y : Fin n) (valueB valueE valueF value : Bool) : Rat :=
  M.regimeMass natural (fun v => decide (v y = value) &&
      decide (v b = valueB ∧ v e = valueE ∧ v f = valueF)) /
    M.regimeMass natural (fun v => decide (v b = valueB ∧ v e = valueE ∧ v f = valueF))

/-- Example 4 in a finite structural model. The premises are the cellwise
independences behind the two Rule 2 exchanges and the identification
`P_{e,f}(y, a, b) = P(y | b, e, f) P(a, b)` returned by Algorithm 1 after the
source's simplification. -/
theorem example4_conditional_effect (M : SCM n Ω) (a b e f y : Fin n)
    (af : a ≠ f) (ef : e ≠ f) (valueA valueB valueE valueF valueY : Bool)
    (observed : 0 < M.regimeMass natural (fun v => decide (v f = valueF) &&
      decide (v a = valueA ∧ v e = valueE ∧ v b = valueB)))
    (exchangeA : (M.exchangeModel (setAt natural f valueF) a (· y)
      (fun v => (v e, v b))).independentAt valueA valueY (valueE, valueB))
    (exchangeE : (M.exchangeModel (setAt natural f valueF) e (· y)
      (fun v => (v a, v b))).independentAt valueE valueY (valueA, valueB))
    (identified : ∀ value, M.regimeMass (setAt (setAt natural f valueF) e valueE)
      (fun v => decide (v y = value ∧ (v a, v b) = (valueA, valueB))) =
        outcomeKernel M b e f y valueB valueE valueF value *
          M.regimeMass natural (fun v => decide (v a = valueA ∧ v b = valueB))) :
    M.regimeMass (setAt (setAt natural f valueF) a valueA)
        (fun v => decide (v y = valueY ∧ (v e, v b) = (valueE, valueB))) /
      M.regimeMass (setAt (setAt natural f valueF) a valueA)
        (fun v => decide ((v e, v b) = (valueE, valueB))) =
      outcomeKernel M b e f y valueB valueE valueF valueY := by
  have freeF : (natural : TianPearl2003.AncestralMarginal.Setting n) f = none := rfl
  have freeA : setAt natural f valueF a = none := by simp [setAt, af, natural]
  have freeE : setAt natural f valueF e = none := by simp [setAt, ef, natural]
  have positive := M.regime_positive_of_natural natural f freeF valueF
    (fun v => decide (v a = valueA ∧ v e = valueE ∧ v b = valueB)) observed
  obtain ⟨_, normalized⟩ := exchanges_then_normalize M (setAt natural f valueF) a e freeA freeE
    (· y) (· b) valueA valueE valueY valueB positive exchangeA exchangeE [false, true]
    (by decide) (fun unit _ => by cases M.values (setAt (setAt natural f valueF) e valueE) unit y <;> simp)
    (fun value => outcomeKernel M b e f y valueB valueE valueF value *
      M.regimeMass natural (fun v => decide (v a = valueA ∧ v b = valueB)))
    (fun value => (identified value).symm)
  rw [← normalized]
  have marginalPositive : 0 < M.regimeMass natural
      (fun v => decide (v a = valueA ∧ v b = valueB)) := by
    apply Std.lt_of_lt_of_le observed
    apply M.regimeMass_mono natural
    intro v holds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds ⊢
    exact ⟨holds.2.1, holds.2.2.2⟩
  have conditioningPositive : 0 < M.regimeMass natural
      (fun v => decide (v b = valueB ∧ v e = valueE ∧ v f = valueF)) := by
    apply Std.lt_of_lt_of_le observed
    apply M.regimeMass_mono natural
    intro v holds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds ⊢
    exact ⟨holds.2.2.2, holds.2.2.1, holds.1⟩
  have kernelSum : ([false, true].map (outcomeKernel M b e f y valueB valueE valueF)).sum = 1 := by
    have split := split_outcome M natural y
      (fun v => decide (v b = valueB ∧ v e = valueE ∧ v f = valueF))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero] at split ⊢
    unfold outcomeKernel
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, split,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt conditioningPositive)]
  exact normalize_kernel_product [false, true] _ _ kernelSum (Rat.ne_of_gt marginalPositive) valueY

end

end OpenCausalScience.Papers.JaberEtAl2022.Figure5
