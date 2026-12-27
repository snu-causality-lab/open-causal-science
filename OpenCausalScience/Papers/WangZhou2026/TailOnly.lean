module
public import OpenCausalScience.Papers.WangQinZhou2023.LocalTransformation

/-! # Tail-only knowledge with selection

Wang and Zhou (2026), https://arxiv.org/abs/2612.24476v1
§2, Definitions 1–6, Appendix C.1.1 Lemma 19, Appendix D Lemmas 29,
32 and 34, and Theorem 3 (proof in D.4).

The vertex argument written first is the endpoint being read. A reference
MAG indexes one MEC throughout. In particular the underlying MEC is never
recomputed from a refinement. Undirected edges are allowed.

Scope of the reduction:
* The rule engine is external. Supply a run of sound refinements after
  setting BK, and the three terminal tests used directly in D.4. Soundness
  of the individual rules (including Theorem 2), termination, full closure
  and the polynomial time bound are outside this module. LocalConflict
  supplies the endpoint conclusions of R12, R15 and R16.
* 'Inputs' below are specialized to the actual initial PMG and terminal H.
  To obtain them from the paper one needs Definition 3 (chordal, balanced,
  complete and constructive) for the input and full R closure of H.
  The predicate C on intermediate PMGs stands for Definition 3 in the
  same MEC. It is abstract since only the transfer from 32 to 34 uses it.
  No circle realization property of C is used as an independent hypothesis.
* We use the semantic specification of the complete local transformation
  from D.1 (also the proof of Lemma 25). The region checks and the three
  phases of Definitions 8–9 and their correctness remain open.
  TailCompleteness supplies the interfaces for Lemmas 19 and 29.
-/

namespace OpenCausalScience.Papers.WangZhou2026.TailOnly

open WangQinZhou2023.LocalBackgroundKnowledge (PMG Mark)
open WangQinZhou2023.LocalTransformation (Agreement)
open Zhang2008OrientationRules.Orientations (AncestralMarks)
open MixedGraph (Reach)

@[expose] public section

variable {n : Nat}

abbrev Neighbors (n : Nat) := Fin n → Prop
abbrev Knowledge (n : Nat) := Fin n → Fin n → Prop

def Head (P : PMG n) (x v : Fin n) := P.markAt x v = some .arrow
def Tail (P : PMG n) (x v : Fin n) := P.markAt x v = some .tail
def Circle (P : PMG n) (x v : Fin n) := P.markAt x v = some .circle
def Incoming (P : PMG n) (x : Fin n) := ∃ v, Head P x v

def MAG (G : MarkedGraph n) := AncestralMarks G ∧ G.HasSeparators

structure Consistent (R : MarkedGraph n) (P : PMG n) (G : MarkedGraph n) : Prop where
  mag : MAG G
  mec : G.SameSeparations R
  agrees : Agreement P G

structure Refines (P H : PMG n) : Prop where
  skeleton : ∀ x v, P.Adjacent x v ↔ H.Adjacent x v
  heads : ∀ {x v}, Head P x v → Head H x v
  tails : ∀ {x v}, Tail P x v → Tail H x v

variable {R G : MarkedGraph n} {P H : PMG n} {B : Knowledge n} {x v : Fin n}

theorem Refines.restrict (r : Refines P H) (g : Consistent R H G) :
    Consistent R P G :=
  ⟨g.mag, g.mec, ⟨fun a b => (r.skeleton a b).trans (g.agrees.adjacent a b),
    fun t => g.agrees.tail (r.tails t), fun h => g.agrees.head (r.heads h)⟩⟩

theorem trichotomy (e : P.Adjacent x v) : Tail P x v ∨ Head P x v ∨ Circle P x v := by
  unfold PMG.Adjacent at e
  unfold Tail Head Circle
  cases h : P.markAt x v with
  | none => simp [h] at e
  | some m => cases m <;> simp

theorem Refines.original (r : Refines P H) (c : Circle H x v) : Circle P x v := by
  have a : H.Adjacent x v := by
    unfold Circle at c
    simp [PMG.Adjacent, c]
  rcases trichotomy ((r.skeleton x v).mpr a) with t | h | o
  · cases (r.tails t).symm.trans c
  · cases (r.heads h).symm.trans c
  · exact o

def Models (R : MarkedGraph n) (P : PMG n) (B : Knowledge n) (G : MarkedGraph n) :=
  Consistent R P G ∧ ∀ a b, B a b → G.arrowheadAt a b = false

/-- Definition 2, restricted to tail requests. -/
structure Correct (R : MarkedGraph n) (P : PMG n) (B : Knowledge n) : Prop where
  circles : ∀ {a b}, B a b → Circle P a b
  possible : ∃ M, Models R P B M

def SoundStep (R : MarkedGraph n) (U V : PMG n) :=
  Refines U V ∧ ∀ M, Consistent R U M → Consistent R V M

def Run (R : MarkedGraph n) (P : PMG n) (B : Knowledge n) (H : PMG n) :=
  ∃ I : PMG n, (∀ a b, B a b → Tail I a b) ∧
    (∀ a b, ¬ B a b → I.markAt a b = P.markAt a b) ∧ Reach (SoundStep R) I H

structure Output (R : MarkedGraph n) (P : PMG n) (B : Knowledge n) (H : PMG n) : Prop where
  refines : Refines P H
  given : ∀ a b, B a b → Tail H a b
  sound : ∀ M, Models R P B M → Consistent R H M

theorem run_sound (bk : Correct R P B) (run : Run R P B H) : Output R P B H := by
  obtain ⟨I, setTail, same, path⟩ := run
  have transport : ∀ U V, Reach (SoundStep R) U V → Output R P B U → Output R P B V := by
    intro U V p
    induction p with
    | refl => exact fun o => o
    | extend _ step ih =>
      intro initial
      have prev := ih initial
      exact ⟨⟨fun a b => (prev.refines.skeleton a b).trans (step.1.skeleton a b),
        fun h => step.1.heads (prev.refines.heads h),
        fun t => step.1.tails (prev.refines.tails t)⟩,
        fun a b k => step.1.tails (prev.given a b k),
        fun M g => step.2 M (prev.sound M g)⟩
  apply transport I H path
  have sk : ∀ a b, P.Adjacent a b ↔ I.Adjacent a b := by
    intro a b
    by_cases k : B a b
    · have c := bk.circles k
      have t := setTail a b k
      unfold Circle at c
      unfold Tail at t
      simp [PMG.Adjacent, c, t]
    · simp only [PMG.Adjacent, same a b k]
  refine ⟨⟨sk, ?_, ?_⟩, setTail, ?_⟩
  · intro a b h
    have k : ¬ B a b := fun z => by cases h.symm.trans (bk.circles z)
    exact (same a b k).trans h
  · intro a b t
    by_cases k : B a b
    · exact setTail a b k
    · exact (same a b k).trans t
  · intro M g
    refine ⟨g.1.mag, g.1.mec, ⟨fun a b => (sk a b).symm.trans
      (g.1.agrees.adjacent a b), ?_, ?_⟩⟩
    · intro a b t
      by_cases k : B a b
      · exact g.2 a b k
      · exact g.1.agrees.tail ((same a b k).symm.trans t)
    · intro a b h
      by_cases k : B a b
      · cases h.symm.trans (setTail a b k)
      · exact g.1.agrees.head ((same a b k).symm.trans h)

theorem model_iff (out : Output R P B H) : Models R P B G ↔ Consistent R H G :=
  ⟨out.sound G, fun g => ⟨out.refines.restrict g, fun a b k =>
    g.agrees.tail (out.given a b k)⟩⟩

/-- Definition 1. Index 0 and index m+1 are the two outer vertices.
The predicate allowed restricts the internal vertices. -/
def Unbridged (H : PMG n) (S allowed : Neighbors n) : Prop :=
  ∃ (m : Nat) (f : Nat → Fin n), 2 ≤ m ∧ S (f 0) ∧ S (f (m+1)) ∧
    Head H (f 0) (f (m+1)) ∧ Head H (f (m+1)) (f 0) ∧
    Head H (f 0) (f 1) ∧ Head H (f (m+1)) (f m) ∧
    (∀ i, 1 ≤ i → i ≤ m → ¬ S (f i) ∧ allowed (f i) ∧
      Circle H (f i) (f (i-1)) ∧ Circle H (f i) (f (i+1))) ∧
    ∀ i j, i < j → j ≤ m+1 → f i ≠ f j ∧
      (i+1 < j → H.Adjacent (f i) (f j) → i = 0 ∧ j = m+1)

def Forward (H : PMG n) (a b : Fin n) :=
  (Circle H a b ∨ Tail H a b) ∧ (Circle H b a ∨ Head H b a)

/-- Definition 4. State remembers the last ordered edge. -/
def U (H : PMG n) (x t z : Fin n) :=
  Forward H x t ∧ ∃ y, Reach (fun p q : Fin n × Fin n =>
    p.2 = q.1 ∧ Forward H q.1 q.2 ∧ p.1 ≠ q.2 ∧
    (¬ H.Adjacent p.1 q.2 ∨ Tail H q.1 q.2)) (x,t) (y,z)

/-- Definition 5. Equal support vertices encode the singleton case. -/
def ImpliesHead (H : PMG n) (x a b v : Fin n) : Prop :=
  let S := fun w => w = a ∨ w = b ∨ Head H x w ∨ w = x
  H.Adjacent x v ∧ v ≠ a ∧ v ≠ b ∧
    ((Circle H x v ∧ ∃ w, (w = a ∨ w = b) ∧ Circle H x w ∧ H.Directed v w) ∨
     (∃ w, U H x v w ∧ S w) ∨ Unbridged H S (U H x v))

inductive J (H : PMG n) (x : Fin n) (S : Neighbors n) : Fin n → Prop where
  | seed {a} : S a → J H x S a
  | fixed {a} : Head H x a → J H x S a
  | add {a b w} : J H x S a → J H x S b → ImpliesHead H x a b w → J H x S w

theorem least {S K : Neighbors n} (seed : ∀ a, S a → K a)
    (fixed : ∀ a, Head H x a → K a)
    (step : ∀ a b w, K a → K b → ImpliesHead H x a b w → K w)
    (j : J H x S v) : K v := by
  induction j with
  | seed h => exact seed _ h
  | fixed h => exact fixed _ h
  | add _ _ h i k => exact step _ _ _ i k h

theorem monotone {S T : Neighbors n} (sub : ∀ a, S a → T a) (j : J H x S v) :
    J H x T v :=
  least (fun a h => J.seed (sub a h)) (fun _ h => J.fixed h)
    (fun _ _ _ => J.add) j

def O (H : PMG n) (x : Fin n) (Q : Neighbors n) (v : Fin n) :=
  Tail H x v ∨ (Circle H x v ∧ ∃ w, Q w ∧ w ≠ v ∧ ¬ H.Adjacent v w)

/-- Definition 6, including the empty-Q exception. -/
def Conflict (H : PMG n) (x : Fin n) (S : Neighbors n) : Prop :=
  let Q := J H x S
  let T := O H x Q
  (∃ w, Q w) ∧ ((∃ w, T w ∧ Tail H w x) ∨ (∃ w, Q w ∧ T w) ∨
    Unbridged H (fun w => Q w ∨ w = x) (fun z => ∃ t, T t ∧ U H x t z))

def E (H : PMG n) (x v : Fin n) := Circle H x v ∧ Tail H v x

def emptySet (n : Nat) : Neighbors n := fun _ => False

structure Closed (H : PMG n) : Prop where
  r12 : ∀ a b, Incoming H a → E H a b → Head H a b
  r15 : ∀ a b, Circle H a b → J H a (emptySet n) b → Head H a b
  r16 : ∀ a b, Circle H a b → Conflict H a (fun w => w = b) → Tail H a b

theorem singleton_safe (cl : Closed H) (c : Circle H x v) :
    ¬ Conflict H x (fun w => w = v) := by
  intro bad
  cases c.symm.trans (cl.r16 x v c bad)

theorem no_extra (cl : Closed H) (inc : Incoming H x) : ¬ E H x v := by
  intro e
  cases e.1.symm.trans (cl.r12 x v inc e)

theorem empty_closure (cl : Closed H) (safe : ¬ Conflict H x (emptySet n)) :
    J H x (emptySet n) = Head H x := by
  funext b
  apply propext
  refine ⟨fun j => ?_, fun h => J.fixed h⟩
  have adj : H.Adjacent x b := by
    refine least (K := H.Adjacent x) ?_ ?_ ?_ j
    · exact fun _ h => False.elim h
    · intro a h
      unfold Head at h
      simp [PMG.Adjacent, h]
    · exact fun _ _ _ _ _ h => h.1
  rcases trichotomy adj with t | h | c
  · exact False.elim (safe ⟨⟨b, j⟩, Or.inr (Or.inl ⟨b, j, Or.inl t⟩)⟩)
  · exact h
  · exact cl.r15 x b c j

/-- D.1. D names only the newly selected circles. -/
def Selected (P H : PMG n) (x : Fin n) (S : Neighbors n) (b : Fin n) :=
  (J H x S b ∨ E H x b) ∧ ¬ Head P x b

def Local (P : PMG n) (x : Fin n) (D : Neighbors n) (M : MarkedGraph n) :=
  ∀ b, M.arrowheadAt x b = true ↔ Head P x b ∨ D b

def Valid (R : MarkedGraph n) (P : PMG n) (x : Fin n) (D : Neighbors n) :=
  (∀ b, D b → Circle P x b) ∧ ∃ M, Consistent R P M ∧ Local P x D M

/-- The class specification of incorporation. No extension of H is required. -/
structure Transform (R : MarkedGraph n) (P : PMG n) (x : Fin n)
    (D : Neighbors n) (L : PMG n) : Prop where
  refines : Refines P L
  class_eq : ∀ M, Consistent R L M ↔ Consistent R P M ∧ Local P x D M

def CompatibleTails (H L : PMG n) :=
  ∀ a b, Tail H a b → ¬ Head L a b

/-- Skeleton reachability restricted to F₀, with the start in F₀ supplied
separately. -/
def Component (P : PMG n) (x : Fin n) :=
  Reach (fun a b => ¬ Incoming P a ∧ P.Adjacent a b ∧ ¬ Incoming P b) x

def Reset (P : PMG n) (x : Fin n) (M N : MarkedGraph n) :=
  (∀ a b, Component P x a → N.arrowheadAt a b = false) ∧
  (∀ a b, ¬ Component P x a → N.arrowheadAt a b = M.arrowheadAt a b)

variable {C : PMG n → Prop}

/-- Precisely the uses of the cited lemmas at P,H. The conflict clause
of 19 alone suffices. The additional source-circle guarantee of 34 is unused.
Validity in 32 concerns a whole local structure before imposing BK.
The MAG in 34 is requested uniformly for every compatible refinement,
without specifying any circle or local request. -/
structure Inputs (R : MarkedGraph n) (P H : PMG n) (C : PMG n → Prop) : Prop where
  lemma19 : ∀ a (S : Neighbors n) (M : MarkedGraph n), (∀ b, S b → H.Adjacent a b) → Consistent R H M →
    (∀ b, S b → M.arrowheadAt a b = true) → ¬ Conflict H a S
  lemma29 : ∀ a M, ¬ Incoming P a → Consistent R P M →
    ∃ N, Consistent R P N ∧ Reset P a M N
  lemma32 : ∀ a (S : Neighbors n), (∀ b, S b → H.Adjacent a b) → (∃ b, J H a S b) →
    ¬ Conflict H a S →
    Valid R P a (Selected P H a S) ∧
      ∃ L, C L ∧ Transform R P a (Selected P H a S) L ∧ CompatibleTails H L
  lemma34 : ∀ L, C L → Refines P L → CompatibleTails H L →
    ∃ M, Consistent R L M ∧ ∀ a b, Tail H a b → M.arrowheadAt a b = false

theorem empty_safe (lem : Inputs R P H C) (g : Consistent R H G) :
    ¬ Conflict H x (emptySet n) :=
  lem.lemma19 x (emptySet n) G (fun _ h => False.elim h) g (fun _ h => False.elim h)

/-- Combine (19) and (20). The resulting MAG realizes exactly Q ∪ E
at x. In particular it need not be the MAG certifying validity in D.1. -/
theorem incorporate (out : Output R P B H) (lem : Inputs R P H C)
    (a : Fin n) (S : Neighbors n) (near : ∀ b, S b → H.Adjacent a b)
    (nonempty : ∃ b, J H a S b) (safe : ¬ Conflict H a S) :
    ∃ M, Models R P B M ∧ ∀ b, M.arrowheadAt a b = true ↔ J H a S b ∨ E H a b := by
  obtain ⟨_, L', eligible, tr, compat⟩ := lem.lemma32 a S near nonempty safe
  obtain ⟨M, g, tails⟩ := lem.lemma34 L' eligible tr.refines compat
  obtain ⟨base, localMarks⟩ := (tr.class_eq M).mp g
  refine ⟨M, ⟨base, fun u b k => tails u b (out.given u b k)⟩, ?_⟩
  intro b
  rw [localMarks b]
  constructor
  · rintro (h | d)
    · exact Or.inl (J.fixed (out.refines.heads h))
    · exact d.1
  · intro q
    by_cases h : Head P a b
    · exact Or.inl h
    · exact Or.inr ⟨q, h⟩

theorem arrow_witness (out : Output R P B H) (cl : Closed H)
    (lem : Inputs R P H C) (c : Circle H x v) :
    ∃ M, Models R P B M ∧ M.arrowheadAt x v = true := by
  have near : ∀ b, b = v → H.Adjacent x b := by
    intro b eq
    subst b
    unfold Circle at c
    simp [PMG.Adjacent, c]
  have j : J H x (fun w => w = v) v := J.seed rfl
  obtain ⟨M, g, marks⟩ := incorporate out lem x _ near ⟨v, j⟩ (singleton_safe cl c)
  exact ⟨M, g, (marks v).mpr (Or.inl j)⟩

/-- First tail branch. Resetting K preserves tail requests even at
other vertices of K. -/
theorem reset_witness (bk : Correct R P B) (lem : Inputs R P H C)
    (free : ¬ Incoming P x) :
    ∃ N, Models R P B N ∧ ∀ b, N.arrowheadAt x b = false := by
  obtain ⟨M, g, known⟩ := bk.possible
  obtain ⟨N, base, inside, outside⟩ := lem.lemma29 x M free g
  refine ⟨N, ⟨base, ?_⟩, fun b => inside x b (.refl x)⟩
  intro a b k
  by_cases mem : Component P x a
  · exact inside a b mem
  · exact (outside a b mem).trans (known a b k)

/-- Second tail branch. One MAG suffices for all circles at x. -/
theorem incoming_witness (bk : Correct R P B) (out : Output R P B H)
    (cl : Closed H) (lem : Inputs R P H C) (inc : Incoming H x) :
    ∃ M, Models R P B M ∧ ∀ b, Circle H x b → M.arrowheadAt x b = false := by
  obtain ⟨G', g⟩ := bk.possible
  have safe := empty_safe (x := x) lem (out.sound G' g)
  have eq := empty_closure cl safe
  have ne : ∃ b, J H x (emptySet n) b := by
    rw [eq]
    exact inc
  obtain ⟨M, base, marks⟩ := incorporate out lem x (emptySet n)
    (fun _ h => False.elim h) ne safe
  refine ⟨M, base, ?_⟩
  intro b c
  cases h : M.arrowheadAt x b with
  | false => rfl
  | true =>
    rcases (marks b).mp h with j | e
    · rw [eq] at j
      cases c.symm.trans j
    · exact False.elim (no_extra cl inc e)

theorem tail_witness (bk : Correct R P B) (out : Output R P B H)
    (cl : Closed H) (lem : Inputs R P H C) (c : Circle H x v) :
    ∃ M, Models R P B M ∧ M.arrowheadAt x v = false := by
  by_cases inc : Incoming P x
  · obtain ⟨a, h⟩ := inc
    obtain ⟨M, g, all⟩ := incoming_witness bk out cl lem
      (x := x) ⟨a, out.refines.heads h⟩
    exact ⟨M, g, all v c⟩
  · obtain ⟨M, g, all⟩ := reset_witness bk lem inc
    exact ⟨M, g, all v⟩

/-- Read absence separately since arrowheadAt returns false on nonedges. -/
def AtMark (M : MarkedGraph n) (a b : Fin n) (bit : Bool) :=
  M.adjacent a b = true ∧ M.arrowheadAt a b = bit

def Both (R : MarkedGraph n) (P : PMG n) (B : Knowledge n) (a b : Fin n) :=
  (∃ M, Models R P B M ∧ AtMark M a b false) ∧
  (∃ M, Models R P B M ∧ AtMark M a b true)

structure Exact (R : MarkedGraph n) (P : PMG n) (B : Knowledge n) (H : PMG n) : Prop where
  nonedge : ∀ a b, H.markAt a b = none ↔ ∀ M, Models R P B M → M.adjacent a b = false
  tail : ∀ a b, Tail H a b ↔ ∀ M, Models R P B M → AtMark M a b false
  arrow : ∀ a b, Head H a b ↔ ∀ M, Models R P B M → AtMark M a b true
  circle : ∀ a b, Circle H a b ↔ Both R P B a b

theorem exact_of_both (bk : Correct R P B) (out : Output R P B H)
    (both : ∀ a b, Circle H a b → Both R P B a b) : Exact R P B H := by
  obtain ⟨W, w⟩ := bk.possible
  have sk := (out.sound W w).agrees.adjacent
  have t : ∀ a b, Tail H a b → ∀ M, Models R P B M → AtMark M a b false := by
    intro a b h M g
    have ag := (out.sound M g).agrees
    refine ⟨(ag.adjacent a b).mp ?_, ag.tail h⟩
    unfold Tail at h
    simp [PMG.Adjacent, h]
  have d : ∀ a b, Head H a b → ∀ M, Models R P B M → AtMark M a b true := by
    intro a b h M g
    have ag := (out.sound M g).agrees
    refine ⟨(ag.adjacent a b).mp ?_, ag.head h⟩
    unfold Head at h
    simp [PMG.Adjacent, h]
  constructor
  · intro a b
    constructor
    · intro e M g
      cases h : M.adjacent a b with
      | false => rfl
      | true =>
        have adj := ((out.sound M g).agrees.adjacent a b).mpr h
        simp [PMG.Adjacent, e] at adj
    · intro absent
      cases e : H.markAt a b with
      | none => rfl
      | some m =>
        have adj : H.Adjacent a b := by simp [PMG.Adjacent, e]
        cases (absent W w).symm.trans ((sk a b).mp adj)
  · intro a b
    refine ⟨t a b, fun all => ?_⟩
    rcases trichotomy ((sk a b).mpr (all W w).1) with h | h | c
    · exact h
    · cases (all W w).2.symm.trans (d a b h W w).2
    · obtain ⟨M, g, p⟩ := (both a b c).2
      cases (all M g).2.symm.trans p.2
  · intro a b
    refine ⟨d a b, fun all => ?_⟩
    rcases trichotomy ((sk a b).mpr (all W w).1) with h | h | c
    · cases (all W w).2.symm.trans (t a b h W w).2
    · exact h
    · obtain ⟨M, g, p⟩ := (both a b c).1
      cases (all M g).2.symm.trans p.2
  · intro a b
    refine ⟨both a b, ?_⟩
    rintro ⟨⟨M, g, p⟩, ⟨N, f, q⟩⟩
    have adj := ((out.sound M g).agrees.adjacent a b).mpr p.1
    rcases trichotomy adj with h | h | c
    · cases (t a b h N f).2.symm.trans q.2
    · cases (d a b h M g).2.symm.trans p.2
    · exact c

/-- Theorem 3, D.4. The reference is required to be a MAG for the paper
interpretation. Only equality of its separation relation is used. -/
theorem theorem3 (bk : Correct R P B) (run : Run R P B H)
    (cl : Closed H) (lem : Inputs R P H C) : Exact R P B H := by
  have out := run_sound bk run
  apply exact_of_both bk out
  intro a b c
  have adj : H.Adjacent a b := by
    unfold Circle at c
    simp [PMG.Adjacent, c]
  obtain ⟨M, g, t⟩ := tail_witness bk out cl lem c
  obtain ⟨N, f, h⟩ := arrow_witness out cl lem c
  exact ⟨⟨M, g, ((out.sound M g).agrees.adjacent a b).mp adj, t⟩,
    ⟨N, f, ((out.sound N f).agrees.adjacent a b).mp adj, h⟩⟩

end
end OpenCausalScience.Papers.WangZhou2026.TailOnly
