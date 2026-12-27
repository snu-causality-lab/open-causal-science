module
public import Std

/-! # Two colors and the remote endpoint

Wang and Zhou (2026), https://arxiv.org/abs/2612.24476v1,
Appendix B.1 (Lemmas 6–8, 11–12), B.2 (Lemmas 13–15, equation (10)
and Theorem 1). We prove the combinatorial and logical reductions.
The graphical construction and MEC arguments are interfaces below.
We do not formalize running times or complexity classes.
-/

namespace OpenCausalScience.Papers.WangZhou2026.Hypergraph

@[expose] public section

variable {V E : Type}

/-- The three positions name i,j,k in the gate construction. Edge names
enumerate distinct unordered triples. The enumeration may repeat names. -/
structure Graph (V E : Type) where
  vertex : E → Fin 3 → V
  distinct : ∀ e i j, vertex e i = vertex e j → i = j
  simple : ∀ e f, (∀ i, ∃ j, vertex e i = vertex f j) → e = f
  edges : List E
  complete : ∀ e, e ∈ edges

variable (G : Graph V E)

def Independent (p : V → Bool) : Prop :=
  ∀ e, ¬ ∀ i, p (G.vertex e i) = true

def Covers (p q : V → Bool) : Prop :=
  ∀ v, p v = true ∨ q v = true

def Proper (c : V → Bool) : Prop :=
  ∀ e (b : Bool), ¬ ∀ i, c (G.vertex e i) = b

def TwoColorable : Prop := ∃ c, Proper G c

/-- Assign the overlap to p. Every vertex outside p must lie in q. -/
theorem colorOfCover {p q : V → Bool} (hp : Independent G p)
    (hq : Independent G q) (hc : Covers p q) : Proper G p := by
  intro e b h
  cases b with
  | true => exact hp e h
  | false =>
    apply hq e
    intro i
    exact (hc (G.vertex e i)).resolve_left (by rw [h i]; decide)

theorem classesOfColor {c : V → Bool} (h : Proper G c) :
    Independent G c ∧ Independent G (fun v => !(c v)) ∧
      Covers c (fun v => !(c v)) := by
  refine ⟨fun e => h e true, ?_, ?_⟩
  · intro e he
    apply h e false
    intro i
    have hi := he i
    cases hv : c (G.vertex e i) with
    | false => rfl
    | true => simp [hv] at hi
  · intro v
    change c v = true ∨ (!(c v)) = true
    cases c v <;> simp

theorem independentCover_iff :
    (∃ p q, Independent G p ∧ Independent G q ∧ Covers p q) ↔ TwoColorable G := by
  constructor
  · rintro ⟨p, q, hp, hq, hc⟩
    exact ⟨p, colorOfCover G hp hq hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun v => !(c v), classesOfColor G hc⟩

def Active (v : V) : Prop := ∃ e, ∃ i, G.vertex e i = v

def Restricted : Prop :=
  (∀ v, Active G v) ∧ ∃ e f : E, e ≠ f

abbrev PaddedVertex := {v // Active G v} ⊕ (Bool × Fin 3)

def paddedVertex : E ⊕ Bool → Fin 3 → PaddedVertex G
  | .inl e, i => .inl ⟨G.vertex e i, e, i, rfl⟩
  | .inr b, i => .inr (b, i)

def pad : Graph (PaddedVertex G) (E ⊕ Bool) where
  vertex := paddedVertex G
  distinct := by
    intro e i j h
    cases e with
    | inl e => exact G.distinct e i j (congrArg Subtype.val (Sum.inl.inj h))
    | inr b => exact congrArg Prod.snd (Sum.inr.inj h)
  simple := by
    intro e f h
    cases e with
    | inl e =>
      cases f with
      | inl f =>
        apply congrArg Sum.inl
        apply G.simple
        intro i
        obtain ⟨j, hj⟩ := h i
        exact ⟨j, congrArg Subtype.val (Sum.inl.inj hj)⟩
      | inr b =>
        obtain ⟨j, hj⟩ := h 0
        cases hj
    | inr a =>
      obtain ⟨j, hj⟩ := h 0
      cases f with
      | inl f => cases hj
      | inr b => exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj hj))
  edges := G.edges.map Sum.inl ++ [.inr false, .inr true]
  complete := by
    intro e
    cases e with
    | inl e => exact List.mem_append_left _ (List.mem_map.mpr ⟨e, G.complete e, rfl⟩)
    | inr b => cases b <;> simp

theorem fresh_disjoint (i j : Fin 3) :
    (pad G).vertex (.inr false) i ≠ (pad G).vertex (.inr true) j := by
  intro h
  have bad : false = true := congrArg Prod.fst (Sum.inr.inj h)
  cases bad

theorem pad_restricted : Restricted (pad G) := by
  refine ⟨?_, .inr false, .inr true, by simp⟩
  intro v
  cases v with
  | inl u =>
    obtain ⟨w, hw⟩ := u
    obtain ⟨e, i, rfl⟩ := hw
    exact ⟨.inl e, i, rfl⟩
  | inr u => exact ⟨.inr u.1, u.2, rfl⟩

def extendColor (c : V → Bool) : PaddedVertex G → Bool
  | .inl v => c v.val
  | .inr (_, i) => decide (i = 0)

theorem extend_proper {c : V → Bool} (hc : Proper G c) :
    Proper (pad G) (extendColor G c) := by
  intro e b h
  cases e with
  | inl e => exact hc e b h
  | inr a =>
    have bad : true = false := (h 0).trans (h 1).symm
    cases bad

/-- Search the edge enumeration, so even the extension back to isolated
vertices only needs decidable vertex equality. -/
def activeDecision [DecidableEq V] (v : V) : Decidable (Active G v) := by
  let test := fun e => (List.finRange 3).any fun i => decide (G.vertex e i = v)
  have eqv : G.edges.any test = true ↔ Active G v := by
    constructor
    · intro hit
      obtain ⟨e, _, he⟩ := List.any_eq_true.mp hit
      unfold test at he
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp he
      exact ⟨e, i, of_decide_eq_true hi⟩
    · rintro ⟨e, i, hi⟩
      refine List.any_eq_true.mpr ⟨e, G.complete e, ?_⟩
      unfold test
      exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hi]⟩
  exact decidable_of_iff (G.edges.any test = true) eqv

def recoverColor [DecidableEq V] (c : PaddedVertex G → Bool) (v : V) : Bool :=
  letI := activeDecision G v
  if h : Active G v then c (.inl ⟨v, h⟩) else false

theorem recover_proper [DecidableEq V] {c : PaddedVertex G → Bool}
    (hc : Proper (pad G) c) : Proper G (recoverColor G c) := by
  intro e b h
  apply hc (.inl e) b
  intro i
  have hi := h i
  have ha : Active G (G.vertex e i) := ⟨e, i, rfl⟩
  simp only [recoverColor, dite_eq_left ha] at hi
  exact hi

/-- Lemma 13, including inputs with no edges. -/
theorem lemma13 [DecidableEq V] :
    Restricted (pad G) ∧ (TwoColorable (pad G) ↔ TwoColorable G) := by
  refine ⟨pad_restricted G, ?_, ?_⟩
  · rintro ⟨c, h⟩
    exact ⟨recoverColor G c, recover_proper G h⟩
  · rintro ⟨c, h⟩
    exact ⟨extendColor G c, extend_proper G h⟩

/-- Distinct named vertices of the endpoint projection of P_E.
The two projected edges are X o→ C and A o→ B. Only the first
endpoint varies in a represented MAG. -/
inductive Port where
  | X | C | A | B

inductive Side where
  | A | X

def queried : Side → Port × Port
  | .A => (.A, .B)
  | .X => (.X, .C)

theorem remote :
    (queried .A).1 ≠ (queried .X).1 ∧ (queried .A).1 ≠ (queried .X).2 ∧
    (queried .A).2 ≠ (queried .X).1 ∧ (queried .A).2 ≠ (queried .X).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- M ranges over *all* MAGs represented by P_E (Lemma 14).
True means an arrowhead at the first endpoint. Terminal and gate
marks are at Y on Y-Zᵢ and Y-K respectively. The last two marks
are at Uᵢ on Uᵢ-B and at Fᵢ on Fᵢ-C. No Uᵢ-C mark is constrained. -/
structure Marks (V E M : Type) where
  first : M → Side → Bool
  terminal : M → Side → V → Bool
  gate : M → Side → E → Bool → Bool
  ub : M → V → Bool
  fc : M → V → Bool

variable {M : Type} (D : Marks V E M)

def BK (m : M) : Prop := D.first m .X = true
def Head (m : M) : Prop := D.first m .A = true
def Tail (m : M) : Prop := D.first m .A = false
def Possible : Prop := ∃ m, BK D m ∧ Head D m
def Forced : Prop := ∀ m, BK D m → Tail D m

/-- Local consequences of the ancestral and MEC arguments in the proof
of Lemma 15 (the PAG versions of Lemmas 11 and 12). The gate pair
is nonadjacent. The forbidden collider path is B-Uᵢ-Fᵢ-C. -/
structure LocalFacts : Prop where
  leftGate : ∀ m y e, D.terminal m y (G.vertex e 0) = true →
    D.terminal m y (G.vertex e 1) = true → D.gate m y e false = true
  rightGate : ∀ m y e, D.terminal m y (G.vertex e 1) = true →
    D.terminal m y (G.vertex e 2) = true → D.gate m y e true = true
  noGateCollider : ∀ m y e, D.gate m y e false = true → D.gate m y e true ≠ true
  ancestryA : ∀ m i, Head D m → D.terminal m .A i = false → D.ub m i = true
  separationBC : ∀ m i, D.ub m i = true → D.fc m i ≠ true
  ancestryX : ∀ m i, BK D m → D.terminal m .X i = false → D.fc m i = true

theorem terminal_independent (L : LocalFacts G D) (m : M) (y : Side) :
    Independent G (D.terminal m y) := by
  intro e h
  exact L.noGateCollider m y e (L.leftGate m y e (h 0) (h 1))
    (L.rightGate m y e (h 1) (h 2))

theorem terminal_cover (L : LocalFacts G D) (m : M) (hx : BK D m) (ha : Head D m) :
    Covers (D.terminal m .A) (D.terminal m .X) := by
  intro i
  cases h : D.terminal m .A i with
  | true => exact Or.inl rfl
  | false =>
    right
    cases k : D.terminal m .X i with
    | true => rfl
    | false => exact False.elim (L.separationBC m i (L.ancestryA m i ha h) (L.ancestryX m i hx k))

theorem colorOfHead (L : LocalFacts G D) (m : M) (hx : BK D m) (ha : Head D m) :
    Proper G (D.terminal m .A) :=
  colorOfCover G (terminal_independent G D L m .A)
    (terminal_independent G D L m .X) (terminal_cover G D L m hx ha)

/-- Graphical operations from Lemmas 6–8. The operations denote the
completed preparation and the reverse topological additions into C and
then B. Their outputs are represented MAGs by construction (Lemma 14).
The B operation's guarantees apply only after the C operation on a
prepared graph whose terminal sets cover. No condition on other inputs. -/
structure Changes where
  prepare : (p q : V → Bool) → Independent G p → Independent G q → M
  addC : M → M
  addB : M → M
  preparedA : ∀ p q hp hq, D.terminal (prepare p q hp hq) .A = p
  preparedX : ∀ p q hp hq, D.terminal (prepare p q hp hq) .X = q
  initialTail : ∀ p q hp hq, Tail D (prepare p q hp hq)
  changeC : ∀ p q hp hq,
    let m := prepare p q hp hq
    BK D (addC m) ∧ D.first (addC m) .A = D.first m .A
  changeB : ∀ p q hp hq,
    let m := prepare p q hp hq
    Covers (D.terminal m .A) (D.terminal m .X) →
    Head D (addB (addC m)) ∧
      D.first (addB (addC m)) .X = D.first (addC m) .X

def emptyClass (_ : V) : Bool := false

theorem empty_independent : Independent G emptyClass := by
  intro e h
  have bad : false = true := h 0
  cases bad

/-- The supplied MAG is computed without a coloring or a target test. -/
def givenModel (T : Changes G D) : M :=
  T.addC (T.prepare emptyClass emptyClass (empty_independent G) (empty_independent G))

theorem given_correct (T : Changes G D) :
    BK D (givenModel G D T) ∧ Tail D (givenModel G D T) := by
  have h := T.changeC emptyClass emptyClass (empty_independent G) (empty_independent G)
  exact ⟨h.1, h.2.trans (T.initialTail _ _ (empty_independent G) (empty_independent G))⟩

theorem headOfCover (T : Changes G D) {p q : V → Bool}
    (hp : Independent G p) (hq : Independent G q) (hc : Covers p q) : Possible D := by
  have cov : Covers (D.terminal (T.prepare p q hp hq) .A)
      (D.terminal (T.prepare p q hp hq) .X) := by
    rw [T.preparedA, T.preparedX]
    exact hc
  have hb := T.changeB p q hp hq cov
  exact ⟨T.addB (T.addC (T.prepare p q hp hq)),
    hb.2.trans (T.changeC p q hp hq).1, hb.1⟩

/-- Lemma 15, equation (10). The local assumptions suffice even without
the input restrictions, which the paper uses to establish the interfaces. -/
theorem lemma15 (L : LocalFacts G D) (T : Changes G D) :
    Possible D ↔ TwoColorable G := by
  constructor
  · rintro ⟨m, hx, ha⟩
    exact ⟨_, colorOfHead G D L m hx ha⟩
  · intro h
    obtain ⟨p, q, hp, hq, hc⟩ := (independentCover_iff G).mpr h
    exact headOfCover G D T hp hq hc

theorem forced_iff : Forced D ↔ ¬ Possible D := by
  constructor
  · rintro h ⟨m, hx, ha⟩
    have bad : false = true := (h m hx).symm.trans ha
    cases bad
  · intro h m hx
    unfold Tail
    cases ha : D.first m .A with
    | false => rfl
    | true => exact False.elim (h ⟨m, hx, ha⟩)

/-- Theorem 1. Instantiate the graphical interfaces only on the restricted
instance. The same supplied witness works for both decision questions. -/
theorem theorem1 [DecidableEq V] (P : Marks (PaddedVertex G) (E ⊕ Bool) M)
    (localProof : Restricted (pad G) → LocalFacts (pad G) P)
    (build : Restricted (pad G) → Changes (pad G) P) :
    (∃ m, BK P m ∧ Tail P m) ∧
    (Possible P ↔ TwoColorable G) ∧ (Forced P ↔ ¬ TwoColorable G) := by
  obtain ⟨hr, he⟩ := lemma13 G
  have hp := (lemma15 (pad G) P (localProof hr) (build hr)).trans he
  exact ⟨⟨_, given_correct (pad G) P (build hr)⟩, hp, (forced_iff P).trans (not_congr hp)⟩

/-- Sum of the two side budgets and the two sink budgets in the proof
of Lemma 2, used again after equation (10). -/
theorem change_budget (q r : Nat) :
    2 * (2*q + 2*q*r + r) + 2 * (1 + 6*q + 2*r) =
      4*q*r + 16*q + 6*r + 2 := by
  simp only [Nat.mul_assoc]
  omega

end

end OpenCausalScience.Papers.WangZhou2026.Hypergraph
