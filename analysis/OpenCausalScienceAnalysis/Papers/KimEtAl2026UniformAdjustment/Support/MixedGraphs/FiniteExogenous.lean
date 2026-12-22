import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.WorldTerms

/-!
Response-table compression for Evidence Appendix C. The full exogenous state
may have any type. Each mechanism table stores its value at every parent tuple.
-/

namespace CtfLean.FiniteExogenous

open CtfLean.WorldTerms

universe u v w l r q

variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {graph : Graph Var}

abbrev ParentValues (Value : Var → Type v) (graph : Graph Var) (x : Var) :=
  (p : Var) → graph.parent p x → Value p

abbrev ResponseTable (Value : Var → Type v) (graph : Graph Var) (x : Var) :=
  ParentValues Value graph x → Value x

abbrev ResponseState (Value : Var → Type v) (graph : Graph Var) :=
  (x : Var) → ResponseTable Value graph x

def responseState (model : Model Value Exo graph) (state : Exo) : ResponseState Value graph :=
  fun x => model.mechanism x state

def tableModel (Value : Var → Type v) (graph : Graph Var) :
    Model Value (ResponseState Value graph) graph :=
  ⟨fun x table parents => table x parents⟩

theorem table_model_response_state (table : ResponseState Value graph) :
    responseState (tableModel Value graph) table = table := rfl

theorem term_compression (model : Model Value Exo graph) (state : Exo)
    {x : Var} (term : Term Value graph x) :
    term.eval (tableModel Value graph) (responseState model state) = term.eval model state := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    simp only [Term.eval, tableModel, responseState]
    apply congrArg (model.mechanism x state)
    funext p edge
    exact ih p edge

theorem hard_compression (model : Model Value Exo graph) (state : Exo)
    (hard : HardIntervention Value) (x : Var) :
    runHard (tableModel Value graph) (responseState model state) hard x =
      runHard model state hard x := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y => runHard (tableModel Value graph) (responseState model state) hard y =
      runHard model state hard y) x ?_
  intro y ih
  conv =>
    lhs
    rw [runHard]
  conv =>
    rhs
    rw [runHard]
  cases h : hard y with
  | some => rfl
  | none =>
    simp only [tableModel, responseState]
    apply congrArg (model.mechanism y state)
    funext p edge
    exact ih p (graph.parentBefore edge)

theorem world_compression (model : Model Value Exo graph) (state : Exo)
    {n : Nat} (plan : WorldPlan Value n) (world : Fin n) (x : Var) :
    runWorld (runHard (tableModel Value graph) (responseState model state)) plan world x =
      runWorld (runHard model state) plan world x :=
  hard_response_agreement_implies_world_agreement _ _ (hard_compression model state) plan world x

theorem term_event_compression (model : Model Value Exo graph) (state : Exo)
    (atoms : List (TermAtom Value graph)) :
    termEventHolds (tableModel Value graph) (responseState model state) atoms ↔
      termEventHolds model state atoms := by
  unfold termEventHolds
  simp only [term_compression model state]

/-- Event probabilities are used through preimages. The identities are agnostic
about the scalar type and probability axioms. -/
abbrev EventMass (State : Type w) (Weight : Type q) := (State → Prop) → Weight

def pushforward {State : Type w} {Image : Type l} {Weight : Type q}
    (mass : EventMass State Weight) (image : State → Image) : EventMass Image Weight :=
  fun event => mass (fun state => event (image state))

theorem pushforward_comp {State : Type w} {Image : Type l} {Second : Type r} {Weight : Type q}
    (mass : EventMass State Weight) (image : State → Image) (second : Image → Second) :
    pushforward (pushforward mass image) second = pushforward mass (second ∘ image) := rfl

/-- The probability axioms needed on a finite target equipped with all subsets. -/
structure FinitelyAdditiveProbability (State : Type w) (Weight : Type q)
    [Zero Weight] [One Weight] [Add Weight] [LE Weight] where
  mass : EventMass State Weight
  empty : mass (fun _ => False) = 0
  total : mass (fun _ => True) = 1
  nonnegative : ∀ event, 0 ≤ mass event
  add_union : ∀ left right, (∀ state, ¬ (left state ∧ right state)) →
    mass (fun state => left state ∨ right state) = mass left + mass right

def FinitelyAdditiveProbability.map {State : Type w} {Image : Type l} {Weight : Type q}
    [Zero Weight] [One Weight] [Add Weight] [LE Weight]
    (law : FinitelyAdditiveProbability State Weight) (image : State → Image) :
    FinitelyAdditiveProbability Image Weight where
  mass := pushforward law.mass image
  empty := law.empty
  total := law.total
  nonnegative event := law.nonnegative (event ∘ image)
  add_union left right disjoint :=
    law.add_union (left ∘ image) (right ∘ image) (fun state => disjoint (image state))

theorem response_law_compression {Weight : Type q} (model : Model Value Exo graph)
    (mass : EventMass Exo Weight) :
    pushforward (pushforward mass (responseState model)) (responseState (tableModel Value graph)) =
      pushforward mass (responseState model) := rfl

theorem term_event_mass_compression {Weight : Type q} (model : Model Value Exo graph)
    (mass : EventMass Exo Weight) (atoms : List (TermAtom Value graph)) :
    pushforward mass (responseState model) (fun table => termEventHolds (tableModel Value graph) table atoms) =
      mass (fun state => termEventHolds model state atoms) := by
  apply congrArg mass
  funext state
  exact propext (term_event_compression model state atoms)

theorem hard_mass_compression {Weight : Type q} (model : Model Value Exo graph)
    (mass : EventMass Exo Weight) (hard : HardIntervention Value) (event : Valuation Value → Prop) :
    pushforward mass (responseState model) (fun table => event (runHard (tableModel Value graph) table hard)) =
      mass (fun state => event (runHard model state hard)) := by
  apply congrArg mass
  funext state
  exact congrArg event (funext (hard_compression model state hard))

theorem world_event_mass_compression {Weight : Type q} (model : Model Value Exo graph)
    (mass : EventMass Exo Weight) {n : Nat} (plan : WorldPlan Value n)
    (atoms : List (WorldAtom Value n)) :
    pushforward mass (responseState model)
      (fun table => worldEventHolds (runWorld (runHard (tableModel Value graph) table) plan) atoms) =
      mass (fun state => worldEventHolds (runWorld (runHard model state) plan) atoms) := by
  apply congrArg mass
  funext state
  exact propext
    (hard_response_agreement_implies_event_agreement _ _ (hard_compression model state) plan atoms)

theorem term_event_ratio_compression {Weight : Type q} [Div Weight]
    (model : Model Value Exo graph) (mass : EventMass Exo Weight)
    (query evidence : List (TermAtom Value graph)) :
    pushforward mass (responseState model)
        (fun table => termEventHolds (tableModel Value graph) table (query ++ evidence)) /
      pushforward mass (responseState model)
        (fun table => termEventHolds (tableModel Value graph) table evidence) =
    mass (fun state => termEventHolds model state (query ++ evidence)) /
      mass (fun state => termEventHolds model state evidence) := by
  rw [term_event_mass_compression, term_event_mass_compression]

def Independent {Left : Type l} {Right : Type r} {Weight : Type q} [Mul Weight]
    (mass : EventMass Exo Weight) (left : Exo → Left) (right : Exo → Right) : Prop :=
  ∀ (leftEvent : Left → Prop) (rightEvent : Right → Prop),
    mass (fun state => leftEvent (left state) ∧ rightEvent (right state)) =
      mass (fun state => leftEvent (left state)) * mass (fun state => rightEvent (right state))

theorem Independent.map {Left : Type l} {Right : Type r} {LeftImage : Type v} {RightImage : Type u}
    {Weight : Type q} [Mul Weight] {mass : EventMass Exo Weight} {left : Exo → Left} {right : Exo → Right}
    (independent : Independent mass left right) (f : Left → LeftImage) (g : Right → RightImage) :
    Independent mass (f ∘ left) (g ∘ right) := by
  intro leftEvent rightEvent
  exact independent (leftEvent ∘ f) (rightEvent ∘ g)

/-- A variable's mechanism only uses its own exogenous coordinate, which can
itself be a tuple and can overlap with other variables' coordinates. -/
structure LocalModel (Value : Var → Type v) (Exo : Type w) (graph : Graph Var) where
  Local : Var → Type l
  project : (x : Var) → Exo → Local x
  mechanism : (x : Var) → Local x → ResponseTable Value graph x

def LocalModel.toModel (localModel : LocalModel Value Exo graph) : Model Value Exo graph :=
  ⟨fun x state => localModel.mechanism x (localModel.project x state)⟩

def restrictBlock {Coordinates : Var → Type l} (block : Var → Prop) (state : (x : Var) → Coordinates x) :
    (x : Subtype block) → Coordinates x.val :=
  fun x => state x.val

def LocalModel.stateBlock (localModel : LocalModel Value Exo graph) (block : Var → Prop) (state : Exo) :
    (x : Subtype block) → localModel.Local x.val :=
  restrictBlock block (fun x => localModel.project x state)

def Nonadjacent (bidirected : Var → Var → Prop) (left right : Var → Prop) : Prop :=
  (∀ x, left x → ¬ right x) ∧
    (∀ x y, left x → right y → ¬ bidirected x y ∧ ¬ bidirected y x)

theorem compressed_block_independence {Weight : Type q} [Mul Weight]
    (localModel : LocalModel Value Exo graph) (mass : EventMass Exo Weight)
    (left right : Var → Prop)
    (independent : Independent mass (localModel.stateBlock left) (localModel.stateBlock right)) :
    Independent (pushforward mass (responseState localModel.toModel))
      (restrictBlock left) (restrictBlock right) := by
  intro leftEvent rightEvent
  exact independent
    (fun coordinates => leftEvent (fun x => localModel.mechanism x.val (coordinates x)))
    (fun coordinates => rightEvent (fun x => localModel.mechanism x.val (coordinates x)))

theorem compressed_block_compatibility {Weight : Type q} [Mul Weight]
    (localModel : LocalModel Value Exo graph) (mass : EventMass Exo Weight)
    (bidirected : Var → Var → Prop)
    (compatible : ∀ left right, Nonadjacent bidirected left right →
      Independent mass (localModel.stateBlock left) (localModel.stateBlock right)) :
    ∀ left right, Nonadjacent bidirected left right →
      Independent (pushforward mass (responseState localModel.toModel))
        (restrictBlock left) (restrictBlock right) := by
  intro left right nonadjacent
  exact compressed_block_independence localModel mass left right (compatible left right nonadjacent)

/-- Finiteness expressed by a list containing every value. -/
def Enumerated (α : Type u) : Prop := ∃ values : List α, ∀ a, a ∈ values

private def update {Index : Type u} {Fiber : Index → Type v} [DecidableEq Index]
    (previous : (i : Index) → Fiber i) (key : Index) (value : Fiber key) (i : Index) : Fiber i :=
  if h : key = i then h ▸ value else previous i

private def assignments {Index : Type u} {Fiber : Index → Type v} [DecidableEq Index]
    (indexValues : List Index) (values : (i : Index) → List (Fiber i))
    (initial : (i : Index) → Fiber i) : List ((i : Index) → Fiber i) :=
  match indexValues with
  | [] => [initial]
  | key :: rest =>
    (assignments rest values initial).flatMap (fun previous => (values key).map (update previous key))

private theorem assignments_contains_restriction {Index : Type u} {Fiber : Index → Type v}
    [DecidableEq Index] (indexValues : List Index) (values : (i : Index) → List (Fiber i))
    (initial target : (i : Index) → Fiber i) (contains : ∀ i, target i ∈ values i) :
    ∃ assignment ∈ assignments indexValues values initial,
      ∀ i ∈ indexValues, assignment i = target i := by
  induction indexValues with
  | nil =>
    exact ⟨initial, List.mem_cons_self, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons key rest ih =>
    obtain ⟨previous, mem, agree⟩ := ih
    refine ⟨update previous key (target key), ?_, ?_⟩
    · exact List.mem_flatMap.mpr
        ⟨previous, mem, List.mem_map.mpr ⟨target key, contains key, rfl⟩⟩
    · intro i hi
      by_cases hk : key = i
      · subst i
        simp [update]
      · have other : i ∈ rest := (List.mem_cons.mp hi).resolve_left (Ne.symm hk)
        simpa only [update, dite_eq_right hk] using agree i other

/-- A dependent product over finite indices with finite fibers is finite. -/
theorem enumerated_pi {Index : Type u} {Fiber : Index → Type v}
    (indices : Enumerated Index) (fibers : ∀ i, Enumerated (Fiber i))
    (initial : (i : Index) → Fiber i) : Enumerated ((i : Index) → Fiber i) := by
  classical
  obtain ⟨indexValues, allIndices⟩ := indices
  let values : (i : Index) → List (Fiber i) := fun i => Classical.choose (fibers i)
  have allValues (i : Index) : ∀ value, value ∈ values i := Classical.choose_spec (fibers i)
  refine ⟨assignments indexValues values initial, ?_⟩
  intro target
  obtain ⟨candidate, mem, agrees⟩ :=
    assignments_contains_restriction indexValues values initial target (fun i => allValues i (target i))
  have eq : candidate = target := funext fun i => agrees i (allIndices i)
  exact eq ▸ mem

private theorem enumerated_of_surjection {Source : Type u} {Image : Type v}
    (enumerated : Enumerated Source) (map : Source → Image)
    (surjective : ∀ x, ∃ a, map a = x) : Enumerated Image := by
  obtain ⟨values, complete⟩ := enumerated
  exact ⟨values.map map, fun x => by
    obtain ⟨a, eq⟩ := surjective x
    exact List.mem_map.mpr ⟨a, complete a, eq⟩⟩

theorem parent_values_finite (variables : Enumerated Var) (domains : ∀ x, Enumerated (Value x))
    (default : Valuation Value) (x : Var) : Enumerated (ParentValues Value graph x) := by
  classical
  apply enumerated_of_surjection (enumerated_pi variables domains default)
    (fun (allValues : Valuation Value) p _ => allValues p)
  intro values
  refine ⟨fun p => if hp : graph.parent p x then values p hp else default p, ?_⟩
  funext p hp
  simp only [dite_eq_left hp]

theorem response_table_finite (variables : Enumerated Var) (domains : ∀ x, Enumerated (Value x))
    (default : Valuation Value) (x : Var) : Enumerated (ResponseTable Value graph x) :=
  enumerated_pi (parent_values_finite (graph := graph) variables domains default x)
    (fun _ => domains x) (fun _ => default x)

theorem response_state_finite (variables : Enumerated Var) (domains : ∀ x, Enumerated (Value x))
    (default : Valuation Value) : Enumerated (ResponseState Value graph) :=
  enumerated_pi variables (response_table_finite (graph := graph) variables domains default)
    (fun x _ => default x)

/-- A compatible response-table model with a finite exogenous state and the
original joint distribution of response tables. -/
theorem finite_exogenous_suffices {Weight : Type q}
    [Zero Weight] [One Weight] [Add Weight] [LE Weight] [Mul Weight]
    (localModel : LocalModel Value Exo graph) (law : FinitelyAdditiveProbability Exo Weight)
    (variables : Enumerated Var) (domains : ∀ x, Enumerated (Value x)) (default : Valuation Value)
    (bidirected : Var → Var → Prop)
    (compatible : ∀ left right, Nonadjacent bidirected left right →
      Independent law.mass (localModel.stateBlock left) (localModel.stateBlock right)) :
    ∃ compressedLaw : FinitelyAdditiveProbability (ResponseState Value graph) Weight,
      Enumerated (ResponseState Value graph) ∧
      pushforward compressedLaw.mass (responseState (tableModel Value graph)) =
        pushforward law.mass (responseState localModel.toModel) ∧
      ∀ left right, Nonadjacent bidirected left right →
        Independent compressedLaw.mass (restrictBlock left) (restrictBlock right) :=
  ⟨law.map (responseState localModel.toModel), response_state_finite variables domains default,
    response_law_compression localModel.toModel law.mass,
    compressed_block_compatibility localModel law.mass bidirected compatible⟩

#print axioms response_state_finite
#print axioms hard_compression
#print axioms FinitelyAdditiveProbability.map
#print axioms response_law_compression
#print axioms term_event_mass_compression
#print axioms hard_mass_compression
#print axioms world_event_mass_compression
#print axioms term_event_ratio_compression
#print axioms compressed_block_compatibility
#print axioms finite_exogenous_suffices

end CtfLean.FiniteExogenous
