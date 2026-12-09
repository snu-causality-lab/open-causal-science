module
public import Std

set_option autoImplicit false

/-! # Checks of published claims in Carey, Lee and Evans (TMLR 2024)

The statements use the December 2024 article and supplement numbering.
Source: https://openreview.net/forum?id=0RUzRV05Jn
-/

@[expose] public section

namespace OpenCausalScience.Papers.CareyEtAl2024.Counterexamples

/-- At level zero the table index is the source. Each further level stores
one bit for every possible table at the previous level. -/
def Fork (Source : Type) : Nat → Type
  | 0 => Source
  | n + 1 => Fork Source n → Bool

def Transcript (Source : Type) : Nat → Type
  | 0 => Source
  | n + 1 => Transcript Source n × Bool

def Assignment (Source : Type) : Nat → Type
  | 0 => Source
  | n + 1 => Assignment Source n × Fork Source (n + 1)

def terminal {Source : Type} : (n : Nat) → Assignment Source n → Fork Source n
  | 0, source => source
  | _ + 1, (_, table) => table

def observe {Source : Type} : (n : Nat) → Assignment Source n → Transcript Source n
  | 0, source => source
  | n + 1, (prefixAssignment, table) =>
      (observe n prefixAssignment, table (terminal n prefixAssignment))

/-- An output transcript is compatible when some preceding tables and source
could have generated it with the given last table. -/
def Compatible {Source : Type} :
    (n : Nat) → Transcript Source n → Fork Source n → Prop
  | 0, observed, source => observed = source
  | n + 1, (observed, bit), table =>
      ∃ previous, Compatible n observed previous ∧ table previous = bit

/-- At J=J'=1, the printed hypothesis asks for lookups with 1≤j<1.
The pair already contains all tables, so an extension must preserve it. -/
theorem printed_lemma13_counterexample :
    ∃ (w other : Transcript Bool 1) (a : Assignment Bool 1),
      w.1 = other.1 ∧ w.2 ≠ other.2 ∧ w.1 = a.1 ∧
      ¬ ∃ extension : Assignment Bool 1, extension.1 = a.1 ∧
          extension.2 = a.2 ∧ observe 1 extension = w ∧
          ¬ Compatible 1 other (terminal 1 extension) := by
  refine ⟨(false, true), (false, false), (false, fun _ => false), rfl,
    Bool.noConfusion, rfl, ?_⟩
  rintro ⟨⟨source, table⟩, hsource, htable, hobserve, _⟩
  change source = false at hsource
  change table = (fun _ => false) at htable
  subst source
  subst table
  exact Bool.noConfusion (congrArg Prod.snd hobserve)

end OpenCausalScience.Papers.CareyEtAl2024.Counterexamples

namespace OpenCausalScience.Papers.CareyEtAl2024.Counterexamples

/-!
## Definition 16 (p. 15) and Appendix C: count responses over all contexts

For b=1, c=2, Definition 16 selects k=4. A complete signature records one
six-bit action for each of four assignments to the remaining context bits.
A fork at this setting is a sixteen-bit table. The injection below shows
that the printed cardinality bound alone cannot force a response collision.
-/

theorem printed_counting_parameters :
    2 ^ (4 : Nat) > (4 + 2) * 1 * 2 ∧
    (∀ k ∈ ([1, 2, 3] : List Nat), ¬ (2 ^ k > (k + 2) * 1 * 2)) ∧
    ¬ (2 ^ (4 : Nat) > (4 + 2) * 2 ^ (1 * 2)) := by
  simp

def signature (table : Fin 16 → Bool) (context : Fin 4) (slot : Fin 6) : Bool :=
  if h : context.val * 6 + slot.val < 16 then table ⟨context.val * 6 + slot.val, h⟩
  else false

theorem printed_bound_allows_injective_signatures : Function.Injective signature := by
  intro a b hs
  funext i
  have hi := i.isLt
  let context : Fin 4 := ⟨i.val / 6, by omega⟩
  let slot : Fin 6 := ⟨i.val % 6, by omega⟩
  have hindex : context.val * 6 + slot.val = i.val := by
    dsimp [context, slot]
    omega
  have hlookup := congrFun (congrFun hs context) slot
  simpa [signature, hindex, hi] using hlookup

end OpenCausalScience.Papers.CareyEtAl2024.Counterexamples

namespace OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.PathExtraction

/-!
## Lemma 26 (p. 20): the retained-context endpoint is conditioned on

In this six-vertex example, X and D are decisions and pX and pD are the
added policy vertices. In the candidate LB
tuple the omitted context is Z and the only retained context is R.
The checks use simple paths, endpoint blocking and collider activation by a
conditioned descendant (Definition 5), and the LB tuple in Definition 7.
Full and prefix sets are fixed points of the functional closure (Definition 6).
-/

inductive Node where
  | q | z | x | r | d | y | pX | pD
  deriving DecidableEq, Repr

def nodes : List Node := [.q, .z, .x, .r, .d, .y, .pX, .pD]

def vertices : List Node := [.q, .z, .x, .r, .d, .y]

def decisions : List Node := [.x, .d]

def edge : Node → Node → Bool
  | .q, .z | .z, .x | .x, .r | .q, .r | .r, .d | .d, .y | .r, .y
  | .pX, .x | .pD, .d => true
  | _, _ => false

def context (action : Node) : List Node :=
  vertices.filter (fun n => edge n action)

def closureStep (conditioned : List Node) : List Node :=
  conditioned ++ decisions.filter (fun n =>
    !(conditioned.contains n) && (context n).all (fun p => conditioned.contains p))

def retainedContexts : List Node :=
  (context .x ++ context .d).filter (fun n => n != .z && !(decisions.contains n))

def candidateRank : Node → Nat
  | .q => 0
  | .pX => 1
  | .pD => 2
  | .z => 3
  | .x => 4
  | .r => 5
  | .d => 6
  | .y => 7

def fullClosure : List Node := [.x, .d, .r]

def prefixClosure : List Node := [.x]

theorem closure_seeds :
    decisions ++ retainedContexts = fullClosure ∧
    decisions.filter (fun action => candidateRank action < candidateRank .r) =
      prefixClosure := by decide

theorem closed_sets :
    closureStep fullClosure = fullClosure ∧
    closureStep prefixClosure = prefixClosure := by decide

def paths {Vertex : Type} [DecidableEq Vertex] (step : Vertex → Vertex → Bool)
    (endNode : Vertex) : Nat → List Vertex → Vertex → List (List Vertex)
  | 0, _, start => if start = endNode then [[start]] else []
  | fuel + 1, remaining, start =>
    if start = endNode then [[start]]
    else (remaining.filter (step start)).flatMap (fun next =>
      (paths step endNode fuel (remaining.erase next) next).map (List.cons start))

def simplePathsOn {Vertex : Type} [DecidableEq Vertex] (vertices : List Vertex)
    (step : Vertex → Vertex → Bool) (start finish : Vertex) : List (List Vertex) :=
  paths step finish vertices.length (vertices.erase start) start

def simplePaths := simplePathsOn nodes

def descendant (a b : Node) : Bool :=
  a != b && !(simplePaths edge a b).isEmpty

def activeInterior {Vertex : Type} [DecidableEq Vertex] (vertices : List Vertex)
    (arrow : Vertex → Vertex → Bool) (conditioned : List Vertex) : List Vertex → Bool
  | a :: b :: c :: tail =>
    let passes := if arrow a b && arrow c b then
      conditioned.contains b || conditioned.any (fun observed =>
        b != observed && !(simplePathsOn vertices arrow b observed).isEmpty)
    else !conditioned.contains b
    passes && activeInterior vertices arrow conditioned (b :: c :: tail)
  | _ => true

def activeConnectionOn {Vertex : Type} [DecidableEq Vertex] (vertices : List Vertex)
    (arrow : Vertex → Vertex → Bool) (conditioned : List Vertex) (a b : Vertex) : Bool :=
  !(conditioned.contains a) && !(conditioned.contains b) &&
    (simplePathsOn vertices (fun u v => arrow u v || arrow v u) a b).any
      (activeInterior vertices arrow conditioned)

def activeConnectionIn := activeConnectionOn nodes

def activeConnection := activeConnectionIn edge

theorem directed_edges_respect_candidate_rank :
    nodes.all (fun a => nodes.all (fun b =>
      !edge a b || decide (candidateRank a < candidateRank b))) = true := by decide

/-- The added policy nodes are leaves on the undirected graph. They cannot
occur on a simple path between original vertices, so the A/B checks on
original endpoints have the same answer on the augmented graph. -/
theorem graph_meets_conditions_A_and_B :
    decisions.all (fun action => descendant action .y) = true ∧
      decisions.all (fun action => (context action).all (fun obs =>
        activeConnection (action :: (context action).erase obs) obs .y)) = true := by decide

theorem lb_tuple_and_clause_I :
    vertices.filter (edge .z) = [.x] ∧
    retainedContexts = [.r] ∧
    activeConnection fullClosure .pX .y = false ∧
    activeConnection fullClosure .pD .y = false := by decide

/-- The ranking Z < X < R < D satisfies condition (III) on the LB tuple. -/
theorem candidate_rank_satisfies_clause_III :
    decisions.all (fun action =>
      (context action).all (fun parent => decide (candidateRank parent < candidateRank action)) &&
      [Node.z, .x, .r, .d].all (fun node =>
        !descendant action node || decide (candidateRank action ≤ candidateRank node))) =
      true := by decide

private theorem order_forced_by_clause_III (rank : Node → Nat)
    (distinct : rank .x ≠ rank .r)
    (parentsFirst : ∀ action ∈ decisions, ∀ p ∈ context action, rank p < rank action)
    (noEarlierDescendant :
      ∀ action ∈ decisions, ∀ node ∈ [Node.z, .x, .r, .d],
        descendant action node = true → ¬ rank node < rank action) :
    rank .z < rank .x ∧ rank .x < rank .r ∧ rank .r < rank .d := by
  have hzx := parentsFirst .x (by decide) .z (by decide)
  have hrd := parentsFirst .d (by decide) .r (by decide)
  have hnrx := noEarlierDescendant .x (by decide) .r (by decide) (by decide)
  exact ⟨hzx, by omega, hrd⟩

/-- Clause (III) forces the relative order of all four tuple members. -/
theorem clause_III_forces_order (rank : Node → Nat)
    (inj : Function.Injective rank)
    (parentsFirst : ∀ action ∈ decisions, ∀ p ∈ context action, rank p < rank action)
    (noEarlierDescendant :
      ∀ action ∈ decisions, ∀ node ∈ [Node.z, .x, .r, .d],
        descendant action node = true → ¬ rank node < rank action) :
    rank .z < rank .x ∧ rank .x < rank .r ∧ rank .r < rank .d :=
  order_forced_by_clause_III rank (fun equal => Node.noConfusion (inj equal))
    parentsFirst noEarlierDescendant

private theorem forbidden_prefix_connection (rank : Node → Nat)
    (distinct : rank .x ≠ rank .r)
    (parentsFirst : ∀ action ∈ decisions, ∀ p ∈ context action, rank p < rank action)
    (noEarlierDescendant :
      ∀ action ∈ decisions, ∀ node ∈ [Node.z, .x, .r, .d],
        descendant action node = true → ¬ rank node < rank action) :
    rank .z < rank .r ∧
      closureStep (decisions.filter (fun action => rank action < rank .r)) = prefixClosure ∧
      activeConnection prefixClosure .z .r = true := by
  obtain ⟨hzx, hxr, hrd⟩ := order_forced_by_clause_III rank distinct parentsFirst noEarlierDescendant
  have hndr : ¬ rank .d < rank .r := by omega
  refine ⟨Nat.lt_trans hzx hxr, ?_, by decide⟩
  have hprefix : decisions.filter (fun action => rank action < rank .r) = prefixClosure := by
    simp [decisions, hxr, hndr, prefixClosure]
  rw [hprefix]
  exact closed_sets.2

/-- Clause (II) fails because the earlier omitted Z is connected to R
given the prefix closure forced by clause (III). -/
theorem clause_II_fails (rank : Node → Nat)
    (inj : Function.Injective rank)
    (parentsFirst : ∀ action ∈ decisions, ∀ p ∈ context action, rank p < rank action)
    (noEarlierDescendant :
      ∀ action ∈ decisions, ∀ node ∈ [Node.z, .x, .r, .d],
        descendant action node = true → ¬ rank node < rank action) :
    rank .z < rank .r ∧
      closureStep (decisions.filter (fun action => rank action < rank .r)) = prefixClosure ∧
      activeConnection prefixClosure .z .r = true :=
  forbidden_prefix_connection rank (fun equal => Node.noConfusion (inj equal))
    parentsFirst noEarlierDescendant

/-- Neither of the endpoints allowed by Lemma 26 has an active information
path. Both have directed control paths, so the information-path
requirement fails. -/
theorem claimed_paths_absent :
    activeConnection fullClosure .z .r = false ∧
    activeConnection fullClosure .z .y = false ∧
    descendant .x .r = true ∧ descendant .x .y = true := by decide

/-- Every factorizing order would satisfy these checks from clauses (II)
and (III). With R the sole retained context, (II) must separate the
earlier omitted Z from R. Distinctness is needed only for X and R. -/
def orderRequirements (rank : Node → Nat) : Prop :=
  rank .x ≠ rank .r ∧
  (∀ action ∈ decisions, ∀ p ∈ context action, rank p < rank action) ∧
  (∀ action ∈ decisions, ∀ node ∈ [Node.z, .x, .r, .d],
    descendant action node = true → ¬ rank node < rank action) ∧
  (rank .z < rank .r →
    activeConnection (closureStep (decisions.filter (fun action => rank action < rank .r)))
      .z .r = false)

/-- The omitted set is {Z} and the latent set is empty. The graph meets A
and B, the tuple meets the target and retained-context requirements, and
no order can satisfy the required clauses. The full closure blocks every
allowed information-path endpoint. -/
theorem printed_lemma26_counterexample :
    decisions.all (fun action => descendant action .y) = true ∧
    decisions.all (fun action => (context action).all (fun obs =>
      activeConnection (action :: (context action).erase obs) obs .y)) = true ∧
    (vertices.filter (edge .z)).all decisions.contains = true ∧
    retainedContexts = [.r] ∧
    (¬ ∃ rank, orderRequirements rank) ∧
    closureStep (decisions ++ retainedContexts) = fullClosure ∧
    (∀ endpoint ∈ retainedContexts ++ [.y], activeConnection fullClosure .z endpoint = false) := by
  refine ⟨graph_meets_conditions_A_and_B.1, graph_meets_conditions_A_and_B.2,
    by decide, lb_tuple_and_clause_I.2.1, ?_, by decide, ?_⟩
  · rintro ⟨rank, distinct, parentsFirst, noEarlierDescendant, separates⟩
    obtain ⟨before, prefixEquation, connected⟩ :=
      forbidden_prefix_connection rank distinct parentsFirst noEarlierDescendant
    have separated := separates before
    rw [prefixEquation, connected] at separated
    contradiction
  · intro endpoint member
    have casesEndpoint : endpoint = .r ∨ endpoint = .y := by
      simpa only [lb_tuple_and_clause_I.2.1, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] using member
    rcases casesEndpoint with rfl | rfl
    · exact claimed_paths_absent.1
    · exact claimed_paths_absent.2.1

end OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.PathExtraction

namespace OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.WeakLB2

/-!
## Supplement Appendix A: the weaker kernel condition in Theorem LB-2

Published supplement: https://openreview.net/attachment?id=0RUzRV05Jn&name=supplementary_material,
Appendix A, printed p. 24.
SHA-256: 00091a106164b85e086e2706b23a0b5790a4934e42c73155b35b2a09c30085f6.
For the six original graph vertices, q = A, x = B, r = C, d = X, and z, y
retain their usual meanings. The policy roots are pX for B and pD for X.

The witness uses the cited nonredundancy hypothesis of Lee and Bareinboim
(NeurIPS 2020, Theorem 1, p. 5), which deletes the tested action before the
context–outcome separation check. The preceding prose in the TMLR supplement
conditions on the action and uses connection as a trigger for redundancy.

The printed independence condition holds for both empty dependency sets
because the exogenous tuple in LB-1 is empty. The resulting fixpoint accepts
deleting both contexts. The exact kernel in NeurIPS Theorem 2 requires
preserving the conditional law given the earlier variables and exogenous
tuple. In the witness, Z is fair marginally and fixed given A and C, so the
empty dependency set fails the kernel equality.
Source <https://proceedings.neurips.cc/paper_files/paper/2020/file/61a10e6abb1149ad9d08f303267f9bc4-Paper.pdf#page=7>.
-/

open PathExtraction (Node vertices nodes activeConnectionIn simplePaths)

def decisionNodes : List Node := [.x, .d]

def arrow : Node → Node → Bool
  | .q, .x | .q, .r | .q, .y | .x, .y | .z, .r | .r, .d | .z, .d | .d, .y
  | .pX, .x | .pD, .d => true
  | _, _ => false

def rank : Node → Nat
  | .q => 0
  | .x => 1
  | .r => 2
  | .z => 3
  | .d => 4
  | .y => 5
  | .pX => 6
  | .pD => 7

def ctx (action : Node) : List Node := vertices.filter (fun parent => arrow parent action)

def omitted : List Node := [.r, .z]

def retained : List Node := [.q]

def originalContextUnion : List Node := ctx .x ++ ctx .d

def reducedContext (action : Node) : List Node := (ctx action).filter (fun n => !omitted.contains n)

def truncatedArrow (action : Node) (a b : Node) : Bool :=
  arrow a b && a != action && b != action

def closureStep (conditioned : List Node) : List Node :=
  conditioned ++ decisionNodes.filter (fun action =>
    !(conditioned.contains action) && (ctx action).all (fun p => conditioned.contains p))

def fullSeed := decisionNodes ++ retained

def desc (parent child : Node) : Bool :=
  parent != child && !(simplePaths arrow parent child).isEmpty

theorem lb1_tuple :
    (originalContextUnion.filter (fun n => !(decisionNodes.contains n))) = [.q, .z, .r] ∧
    (originalContextUnion.filter (fun n =>
      !(decisionNodes.contains n) && !(retained.contains n))).all omitted.contains = true ∧
    (omitted.all (fun n => !(retained.contains n) && !(decisionNodes.contains n))) = true ∧
    closureStep fullSeed = fullSeed ∧
    activeConnectionIn arrow fullSeed .pX .y = false ∧
    activeConnectionIn arrow fullSeed .pD .y = false ∧
    ((decisionNodes ++ omitted).filter (fun n => rank n < rank .q)).isEmpty = true ∧
    decisionNodes.all (fun action =>
      (ctx action).all (fun parent => rank parent < rank action) &&
      (decisionNodes ++ retained ++ omitted).all (fun candidate =>
        !desc action candidate || decide (rank action ≤ rank candidate))) = true := by decide

theorem nonredundancy :
    decisionNodes.all (fun action =>
      desc action .y &&
      (ctx action).all (fun obs =>
        activeConnectionIn (truncatedArrow action) ((ctx action).erase obs) obs .y)) =
      true := by decide

/-- For the A context of B, the TMLR prose's connection trigger holds
at the same time as the cited criterion's nonredundancy check. -/
theorem printed_redundancy_trigger : activeConnectionIn arrow [.x] .q .y = true :=
  by decide

/-- A Boolean event involving an empty tuple has constant value. This is the
unnormalized counting equality for independence of that event from any event. -/
theorem independent_of_empty_tuple {World : Type} (worlds : List World)
    (event : World → Bool) (emptyTupleEvent : Unit → Bool) :
    worlds.countP (fun w => event w && emptyTupleEvent ()) * worlds.length =
      worlds.countP event * worlds.countP (fun _ => emptyTupleEvent ()) := by
  cases emptyTupleEvent () <;> simp

/-- With both dependency lists empty, each omitted variable enters the
published fixpoint iteration immediately. -/
def weakStep (current : List Node) : List Node :=
  let closed := closureStep current
  closed ++ omitted.filter (fun n => !(closed.contains n))

theorem weak_fixpoint_accepts :
    let bFixed := weakStep (weakStep (reducedContext .x))
    let xFixed := weakStep (weakStep (reducedContext .d))
    weakStep bFixed = bFixed ∧ weakStep xFixed = xFixed ∧
    (ctx .x).all bFixed.contains = true ∧ (ctx .d).all xFixed.contains = true := by decide

def worlds : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def observedC (a z : Bool) : Bool := xor a z

def reward (a b x : Bool) : Nat := (if x = a then 2 else 0) + (if b = a then 1 else 0)

def score (b : Bool → Bool) (x : Bool → Bool → Bool) : Nat :=
  (worlds.map (fun (a, z) => reward a (b a) (x (observedC a z) z))).sum

def reducedScore (b : Bool → Bool) (x : Bool) : Nat :=
  score b (fun _ _ => x)

theorem reward_upper (a b x : Bool) : reward a b x ≤ 3 := by
  cases a <;> cases b <;> cases x <;> decide

theorem full_score_upper (b : Bool → Bool) (x : Bool → Bool → Bool) :
    score b x ≤ 12 := by
  have hff := reward_upper false (b false) (x (observedC false false) false)
  have hft := reward_upper false (b false) (x (observedC false true) true)
  have htf := reward_upper true (b true) (x (observedC true false) false)
  have htt := reward_upper true (b true) (x (observedC true true) true)
  simp only [score, worlds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem full_attains_ceiling : score id xor = 12 := by decide

theorem reduced_score_upper (b : Bool → Bool) (x : Bool) :
    reducedScore b x ≤ 8 := by
  cases x <;> cases hb₀ : b false <;> cases hb₁ : b true <;>
    simp [reducedScore, score, worlds, reward, hb₀, hb₁]

theorem reduced_attains_ceiling : reducedScore id false = 8 := by decide

/-- The four equiprobable worlds give attained optima 12/4 and 8/4.
The paper's policy class attains its maximum at a deterministic policy
(Lee and Bareinboim, 2020, Proposition 1). -/
theorem printed_lb2_score_gap :
    score id xor = 3 * worlds.length ∧
    (∀ b x, score b x ≤ score id xor) ∧
    reducedScore id false = 2 * worlds.length ∧
    (∀ b x, reducedScore b x ≤ reducedScore id false) ∧
    reducedScore id false < score id xor := by
  refine ⟨by decide, ?_, by decide, ?_, by decide⟩
  · intro b x
    rw [full_attains_ceiling]
    exact full_score_upper b x
  · intro b x
    rw [reduced_attains_ceiling]
    exact reduced_score_upper b x

/-- Conditional probability of Z=0 given A=C=0 is 1; marginal probability
is 1/2. The integer equality is cross multiplication of the two fractions. -/
theorem no_empty_exact_kernel :
    let prior := fun w : Bool × Bool => !w.1 && !observedC w.1 w.2
    let target := fun w : Bool × Bool => !w.2
    (worlds.countP (fun w => prior w && target w)) * worlds.length ≠
      worlds.countP target * worlds.countP prior := by decide

end OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.WeakLB2

namespace OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.Lemma21

/-!
## Lemma 21 (p. 18): the printed antecedent includes the copying optimum

Use the directed single-channel case with arrows A → X0, A → Y and X0 → Y.
The control path is A → X0 → Y and its information channel is A → Y.
The source is uniform on the payload alphabet of size 2^k, and utility is
one exactly when the reported control payload agrees with the source.
The fraction of agreements is both the agreement probability and mean utility.
The proof in the paper requires agreement with probability one at optimum,
while the printed statement concludes nonoptimality when the probability
is not strictly less than one.
-/

def agreementCount {k : Nat} (policy : Fin (2 ^ k) → Fin (2 ^ k)) : Nat :=
  (List.finRange (2 ^ k)).countP (fun source => policy source == source)

theorem printed_lemma21_counterexample (k : Nat) :
    ¬ agreementCount (k := k) id < (List.finRange (2 ^ k)).length ∧
      (∀ policy, agreementCount (k := k) policy ≤ agreementCount (k := k) id) := by
  have perfect : agreementCount (k := k) id = (List.finRange (2 ^ k)).length := by
    simp [agreementCount]
  rw [perfect]
  exact ⟨Nat.lt_irrefl _, fun _ => List.countP_le_length⟩

end OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.Lemma21

namespace OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.Lemma23

/-!
## A path configuration excluded by the proof of Lemma 23

Published source: https://openreview.net/pdf?id=0RUzRV05Jn, Lemma 23 on pp. 18–19.
Published supplement: https://openreview.net/attachment?id=0RUzRV05Jn&name=supplementary_material,
Appendix B.7, printed p. 28.

The middle fork leg can meet the control path at its terminal chance
parent P, a descendant of the intersection decision T. The witness meets
A, B and C and refutes the path exclusion in the proof. The probability
equality in Lemma 23 is outside this check.
-/

open PathExtraction (simplePathsOn activeInterior activeConnectionOn)

inductive Vertex where
  | a | e | t | next | p | u | w | v | relay | y | piT | piNext | piRelay
  deriving DecidableEq

def vertices : List Vertex := [.a, .e, .t, .next, .p, .u, .w, .v, .relay, .y]

def augmented : List Vertex := vertices ++ [.piT, .piNext, .piRelay]

def actions : List Vertex := [.t, .next, .relay]

def arrow : Vertex → Vertex → Bool
  | .a, .t | .a, .y | .e, .t | .t, .next | .next, .p | .p, .y
  | .u, .e | .u, .p | .p, .w | .v, .w | .v, .y | .w, .relay | .relay, .y
  | .piT, .t | .piNext, .next | .piRelay, .relay => true
  | _, _ => false

def policyVertex : Vertex → Vertex
  | .t => .piT
  | .next => .piNext
  | _ => .piRelay

def order : List Vertex :=
  [.piT, .piNext, .piRelay, .a, .u, .v, .e, .t, .next, .p, .w, .relay, .y]

def ctx (action : Vertex) : List Vertex := vertices.filter (fun parent => arrow parent action)

def closureStep (conditioned : List Vertex) : List Vertex :=
  conditioned ++ actions.filter (fun action =>
    !(conditioned.contains action) && (ctx action).all (fun parent => conditioned.contains parent))

def seed (obs : Vertex) : List Vertex :=
  let rest := actions.erase obs
  (rest ++ rest.flatMap ctx).filter (· != obs)

theorem valid_topological_order :
    order.Nodup ∧
    augmented.all (fun x => order.contains x) = true ∧
    augmented.all (fun x => augmented.all (fun child =>
      !arrow x child || decide (order.idxOf x < order.idxOf child))) = true := by decide

theorem conditioning_seeds_already_closed :
    actions.all (fun action => (ctx action).all (fun obs =>
      decide (closureStep (seed obs) = seed obs))) = true := by decide

theorem conditions_ABC :
    actions.all (fun action =>
      !(simplePathsOn vertices arrow action .y).isEmpty &&
      (ctx action).all (fun obs =>
        activeConnectionOn vertices arrow (action :: (ctx action).erase obs) obs .y &&
        activeConnectionOn augmented arrow (seed obs) (policyVertex action) .y)) =
      true := by decide

def control : List Vertex := [.a, .t, .next, .p, .y]

def info : List Vertex := [.t, .e, .u, .p, .w, .v, .y]

def auxiliary : List Vertex := [.w, .relay, .y]

/-- The numbered auxiliary path for the initial junction T can go along d.
The path for collider W is the separate auxiliary path named above. -/
theorem available_materiality_paths :
    (simplePathsOn vertices arrow .a .y).contains control = true ∧
    (simplePathsOn vertices arrow .t .y).contains [.t, .next, .p, .y] = true ∧
    (simplePathsOn vertices arrow .w .y).contains auxiliary = true ∧
    (simplePathsOn vertices arrow .a .y).contains [.a, .y] = true ∧
    activeInterior vertices arrow (seed .a) [.a, .y] = true ∧
    (simplePathsOn vertices (fun source target => arrow source target || arrow target source) .t .y).contains info =
      true ∧
    activeInterior vertices arrow (seed .t) info = true ∧
    (!(seed .t).contains .t && !(seed .t).contains .y) = true ∧
    (ctx .t).contains .e = true ∧ (ctx .next).contains .e = false ∧
    (ctx .relay).contains .e = false := by decide

/-- P is the last control-path parent and lies on the U → W leg. U has a
directed route into the actual context E, but U itself is not observed by T. -/
theorem path_exclusion_fails :
    control.reverse.take 2 = [.y, .p] ∧
    (simplePathsOn vertices arrow .t .p).contains [.t, .next, .p] = true ∧
    (simplePathsOn vertices arrow .u .w).contains [.u, .p, .w] = true ∧
    (simplePathsOn vertices arrow .u .t).contains [.u, .e, .t] = true ∧
    (ctx .t).contains .u = false := by decide

end OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.Lemma23

namespace OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.Figure11

/-!
## Figure 11 and its proposed policy, pp. 21–22

The diagram's arrows into Y come from V, X0, X3, A1, A2 and A3. The
displayed blue term reads X2. The calculation below holds the displayed
parents' values fixed and varies X2 in the formula. It also evaluates the
blue term on the published XOR assignments, interpreting the policy's
scalar X0 expression as the first bit used by this term.
-/

inductive Site where
  | v | x0 | x2 | x3 | a1 | a2 | a3
  deriving DecidableEq

def outcomeParents : List Site := [.v, .x0, .x3, .a1, .a2, .a3]

def printedUtility (v : Bool → Bool) (x0 : Bool × Bool) (x2 : Bool) : Nat :=
  (if v x0.1 = x0.2 then 10 else 0) + (if x2 = x0.1 then 1 else 0)

theorem printed_utility_reads_nonparent :
    Site.x2 ∉ outcomeParents ∧
      printedUtility (fun _ => false) (false, false) false ≠
      printedUtility (fun _ => false) (false, false) true := by decide

def printedBlueTerm (z : Bool) : Nat :=
  let x2 := xor z z
  let x3 := xor x2 z
  let x0First := xor x2 x3
  if x2 = x0First then 1 else 0

/-- The blue payoff under the displayed policy when Z0 is false or true. -/
theorem printed_policy_blue_term : printedBlueTerm false = 1 ∧ printedBlueTerm true = 0 :=
  by decide

end OpenCausalScience.Papers.CareyEtAl2024.Counterexamples.Figure11

end
