module
public import OpenCausalScience.Papers.WangQinZhou2023.LocalBackgroundKnowledge

/-! # Exact endpoint search by complete local transformations

Tian-Zuo Wang and Zhi-Hua Zhou, *Complete Causal Structure Identification
with Background Knowledge is NP-hard in the Presence of Latent Variables*,
https://arxiv.org/pdf/2612.24476v1, §3.2, Algorithm 1, Proposition 1 and
Corollary 2. Appendix B.3, Lemma 16, equations (11)–(14).

The MAG class and the local transformation procedure are parameters.
`LocalLaws` isolates the uses of Definition 3 and Appendix D.1, Lemma 24(i).
The counts concern the search tree, excluding the cost of generating
subsets, computing H, testing validity, and performing transformations.
-/

namespace OpenCausalScience.Papers.WangZhou2026.EndpointSearch

open OpenCausalScience.Papers.WangQinZhou2023.LocalBackgroundKnowledge (PMG Mark)

@[expose] public section

variable {n : Nat}

/-- True means arrowhead. Pad nonedges with false so rows are canonical. -/
abbrev Row (n : Nat) := Fin n → Bool
abbrev Model (n : Nat) := Fin n → Row n

def bit : Option Mark → Bool
  | some .arrow => true
  | _ => false

def Allows (p : Option Mark) (b : Bool) : Prop :=
  p = some .circle ∨ b = bit p

def Fits (G : PMG n) (M : Model n) : Prop :=
  ∀ x y, Allows (G.markAt x y) (M x y)

def CompatibleMarks (G H : PMG n) : Prop :=
  ∀ x y, ∃ b, Allows (G.markAt x y) b ∧ Allows (H.markAt x y) b

def Clique (H : PMG n) (d : Row n) : Prop :=
  ∀ u v, d u = true → d v = true → u ≠ v → H.Adjacent u v

/-- The represented class is interpreted on one fixed skeleton.
`ready` stands for compatibility with local transformations. -/
structure Local (n : Nat) where
  represents : PMG n → Model n → Prop
  ready : PMG n → Prop
  valid : PMG n → Fin n → Row n → Prop
  update : PMG n → Fin n → Row n → PMG n

structure LocalLaws (T : Local n) : Prop where
  agrees : ∀ G M, T.represents G M → Fits G M
  constructive : ∀ G, T.ready G → ∃ M, T.represents G M
  complete : ∀ G, T.ready G → ∀ x y, G.markAt x y = some .circle →
    ∀ b : Bool, ∃ M, T.represents G M ∧ M x y = b
  test : ∀ G, T.ready G → ∀ x r,
    T.valid G x r ↔ ∃ M, T.represents G M ∧ M x = r
  preserve : ∀ G, T.ready G → ∀ x r, T.valid G x r → T.ready (T.update G x r)
  restrict : ∀ G, T.ready G → ∀ x r, T.valid G x r → ∀ M,
    T.represents (T.update G x r) M ↔ T.represents G M ∧ M x = r

/-- Only the pruned search needs the necessary clique condition of
Lemma 24(i). The skeleton premise is restricted to ready states. -/
structure CliqueLaws (T : Local n) (H : PMG n) : Prop where
  skeleton : ∀ G, T.ready G → ∀ u v, G.Adjacent u v ↔ H.Adjacent u v
  necessary : ∀ G, T.ready G → ∀ x r, T.valid G x r →
    ∀ u v, G.markAt x u = some .circle → G.markAt x v = some .circle →
      r u = true → r v = true → u ≠ v → G.Adjacent u v

/-- A list of subsets of C_x(H), encoded by characteristic functions. -/
abbrev Catalog (n : Nat) := Fin n → List (Row n)

def SubsetAt (H : PMG n) (x : Fin n) (d : Row n) : Prop :=
  ∀ y, d y = true → H.markAt x y = some .circle

def Common (G H : PMG n) (x : Fin n) (d : Row n) : Prop :=
  SubsetAt G x d ∧ SubsetAt H x d

/-- Read forced marks from G first, then H. Conflicts are checked separately. -/
def fill (G H : PMG n) (x : Fin n) (d : Row n) : Row n :=
  fun y => if G.markAt x y = some .circle then
    if H.markAt x y = some .circle then d y else bit (H.markAt x y)
  else bit (G.markAt x y)

def mask (G H : PMG n) (x : Fin n) (r : Row n) : Row n :=
  fun y => if G.markAt x y = some .circle ∧ H.markAt x y = some .circle then r y else false

theorem mask_spec (G H : PMG n) (x : Fin n) (r : Row n) (y : Fin n)
    (h : mask G H x r y = true) :
    G.markAt x y = some .circle ∧ H.markAt x y = some .circle ∧ r y = true := by
  unfold mask at h
  split at h
  · rename_i hc
    exact ⟨hc.1, hc.2, h⟩
  · contradiction

theorem fill_mask {G H : PMG n} {M : Model n} (g : Fits G M) (h : Fits H M)
    (x : Fin n) : fill G H x (mask G H x (M x)) = M x := by
  funext y
  by_cases a : G.markAt x y = some .circle
  · by_cases b : H.markAt x y = some .circle
    · simp [fill, mask, a, b]
    · simp only [fill, ite_eq_left a, ite_eq_right b]
      exact ((h x y).resolve_left b).symm
  · simp only [fill, ite_eq_right a]
    exact ((g x y).resolve_left a).symm

variable {T : Local n} {H G : PMG n} {D : Catalog n}

/-- Coverage of the *local* loop, before transformation or conflict testing. -/
def Enumerates (T : Local n) (H : PMG n) (D : Catalog n) : Prop :=
  ∀ G, T.ready G → ∀ x r, T.valid G x r → mask G H x r ∈ D x

theorem all_subsets (lists : ∀ x d, SubsetAt H x d → d ∈ D x) :
    Enumerates T H D := by
  intro G _ x r _
  exact lists x _ fun y hy => (mask_spec G H x r y hy).2.1

theorem clique_subsets (c : CliqueLaws T H)
    (lists : ∀ x d, SubsetAt H x d → Clique H d → d ∈ D x) :
    Enumerates T H D := by
  intro G hg x r hv
  apply lists
  · exact fun y hy => (mask_spec G H x r y hy).2.1
  intro u v hu hv' ne
  obtain ⟨gu, _, ru⟩ := mask_spec G H x r u hu
  obtain ⟨gv, _, rv⟩ := mask_spec G H x r v hv'
  exact (c.skeleton G hg u v).mp (c.necessary G hg x r hv u v gu gv ru rv ne)

open scoped Classical

/-- Algorithm 1, line 10. Count these even when line 11 or 13 fails. -/
noncomputable def choices (H : PMG n) (D : Catalog n) (G : PMG n) (x : Fin n) :=
  (D x).filter fun d => decide (Common G H x d ∧
    ∀ y, Allows (H.markAt x y) (fill G H x d y))

/-- Lines 11–14. -/
noncomputable def children (T : Local n) (H : PMG n) (D : Catalog n)
    (G : PMG n) (x : Fin n) : List (PMG n) :=
  ((choices H D G x).filter fun d => decide
    (T.valid G x (fill G H x d) ∧ CompatibleMarks (T.update G x (fill G H x d)) H)).map
      fun d => T.update G x (fill G H x d)

noncomputable def leaves (T : Local n) (H : PMG n) (D : Catalog n) :
    List (Fin n) → PMG n → List (PMG n)
  | [], G => [G]
  | x :: xs, G => (children T H D G x).flatMap fun J => leaves T H D xs J

theorem follow_step (law : LocalLaws T) (enum : Enumerates T H D)
    (hg : T.ready G) {M : Model n} (gm : T.represents G M) (hm : Fits H M)
    (x : Fin n) :
    ∃ J ∈ children T H D G x, T.ready J ∧ T.represents J M := by
  have valid := (law.test G hg x (M x)).mpr ⟨M, gm, rfl⟩
  have next := (law.restrict G hg x (M x) valid M).mpr ⟨gm, rfl⟩
  have ok : CompatibleMarks (T.update G x (M x)) H :=
    fun u v => ⟨M u v, law.agrees _ _ next u v, hm u v⟩
  have eq := fill_mask (law.agrees _ _ gm) hm x
  refine ⟨_, ?_, law.preserve G hg x (M x) valid, next⟩
  simp only [children, choices, List.mem_map, List.mem_filter, decide_eq_true_eq]
  have common : Common G H x (mask G H x (M x)) :=
    ⟨fun y hy => (mask_spec G H x (M x) y hy).1,
     fun y hy => (mask_spec G H x (M x) y hy).2.1⟩
  refine ⟨mask G H x (M x), ?_⟩
  rw [eq]
  exact ⟨⟨⟨enum G hg x _ valid, common, hm x⟩, valid, ok⟩, rfl⟩

theorem branch_coverage (law : LocalLaws T) (enum : Enumerates T H D)
    (xs : List (Fin n)) (hg : T.ready G) {M : Model n}
    (gm : T.represents G M) (hm : Fits H M) :
    ∃ L ∈ leaves T H D xs G, T.represents L M := by
  induction xs generalizing G with
  | nil => exact ⟨G, by simp [leaves], gm⟩
  | cons x xs ih =>
    obtain ⟨J, hj, ready, jm⟩ := follow_step law enum hg gm hm x
    obtain ⟨L, hl, lm⟩ := ih ready jm
    rw [leaves]
    exact ⟨L, List.mem_flatMap.mpr ⟨J, hj, hl⟩, lm⟩

/-- Every retained leaf is ready, and every represented model satisfies
all the processed rows of H, including rows processed before later updates. -/
theorem leaf_sound (law : LocalLaws T) (xs : List (Fin n)) (hg : T.ready G)
    {L : PMG n} (hl : L ∈ leaves T H D xs G) :
    T.ready L ∧ ∀ M, T.represents L M →
      T.represents G M ∧ ∀ x ∈ xs, ∀ y, Allows (H.markAt x y) (M x y) := by
  induction xs generalizing G with
  | nil =>
    simp only [leaves, List.mem_singleton] at hl
    subst L
    exact ⟨hg, fun _ hm => ⟨hm, by simp⟩⟩
  | cons x xs ih =>
    rw [leaves] at hl
    obtain ⟨J, hj, rest⟩ := List.mem_flatMap.mp hl
    simp only [children, choices, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
    obtain ⟨d, ⟨⟨_, _, fits⟩, valid, _⟩, rfl⟩ := hj
    obtain ⟨ready, back⟩ := ih (law.preserve G hg x _ valid) rest
    refine ⟨ready, ?_⟩
    intro M lm
    obtain ⟨jm, tail⟩ := back M lm
    obtain ⟨gm, row⟩ := (law.restrict G hg x _ valid M).mp jm
    refine ⟨gm, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [row]
      exact fits
    · exact tail z hz

abbrev Knowledge (n : Nat) := Fin n → Fin n → Bool → Prop

def Target (T : Local n) (G : PMG n) (B : Knowledge n) (M : Model n) : Prop :=
  T.represents G M ∧ ∀ x y b, B x y b → M x y = b

/-- H incorporates BK and is sound. No readiness assumption on H.
The order may contain repetitions or extra vertices. -/
structure Input (T : Local n) (G H : PMG n) (B : Knowledge n)
    (xs : List (Fin n)) : Prop where
  root : T.ready G
  covers : ∀ x y b, B x y b → x ∈ xs
  incorporates : ∀ x y b, B x y b → ∀ a, Allows (H.markAt x y) a → a = b
  sound : ∀ M, Target T G B M → Fits H M

variable {B : Knowledge n} {xs : List (Fin n)}

/-- Lemma 16, (13). -/
theorem exact_union (law : LocalLaws T) (enum : Enumerates T H D)
    (p : Input T G H B xs) (M : Model n) :
    Target T G B M ↔ ∃ L ∈ leaves T H D xs G, T.represents L M := by
  constructor
  · intro m
    exact branch_coverage law enum xs p.root m.1 (p.sound M m)
  · rintro ⟨L, hl, lm⟩
    obtain ⟨gm, rows⟩ := (leaf_sound law xs p.root hl).2 M lm
    exact ⟨gm, fun x y b h => p.incorporates x y b h _ (rows x (p.covers x y b h) y)⟩

theorem nonempty_search (law : LocalLaws T) (enum : Enumerates T H D)
    (p : Input T G H B xs) (consistent : ∃ M, Target T G B M) :
    ∃ L ∈ leaves T H D xs G, T.ready L := by
  obtain ⟨M, m⟩ := consistent
  obtain ⟨L, hl, _⟩ := (exact_union law enum p M).mp m
  exact ⟨L, hl, (leaf_sound law xs p.root hl).1⟩

/-- Line 7 takes a union, recording both bits at every circle.
Read endpoint conclusions on adjacent pairs of the common skeleton. -/
def Recorded (ls : List (PMG n)) (x y : Fin n) (b : Bool) : Prop :=
  ∃ L ∈ ls, Allows (L.markAt x y) b

/-- Lemma 16, (14). No simultaneous realization of several circles is needed. -/
theorem exact_marks (law : LocalLaws T) (enum : Enumerates T H D)
    (p : Input T G H B xs) (x y : Fin n) (b : Bool) :
    Recorded (leaves T H D xs G) x y b ↔ ∃ M, Target T G B M ∧ M x y = b := by
  constructor
  · rintro ⟨L, hl, allowed⟩
    have ready := (leaf_sound law xs p.root hl).1
    have witness : ∃ M, T.represents L M ∧ M x y = b := by
      by_cases c : L.markAt x y = some .circle
      · exact law.complete L ready x y c b
      obtain ⟨M, lm⟩ := law.constructive L ready
      exact ⟨M, lm, ((law.agrees L M lm x y).resolve_left c).trans
        (allowed.resolve_left c).symm⟩
    obtain ⟨M, lm, eq⟩ := witness
    exact ⟨M, (exact_union law enum p M).mpr ⟨L, hl, lm⟩, eq⟩
  · rintro ⟨M, m, rfl⟩
    obtain ⟨L, hl, lm⟩ := (exact_union law enum p M).mp m
    exact ⟨L, hl, law.agrees L M lm x y⟩

/-- Algorithm 1, line 4. Consistency rules out an empty record. -/
theorem singleton_iff_invariant (law : LocalLaws T) (enum : Enumerates T H D)
    (p : Input T G H B xs) (consistent : ∃ M, Target T G B M)
    (x y : Fin n) (b : Bool) :
    (∀ a, Recorded (leaves T H D xs G) x y a ↔ a = b) ↔
      ∀ M, Target T G B M → M x y = b := by
  constructor
  · intro single M m
    exact (single _).mp ((exact_marks law enum p x y _).mpr ⟨M, m, rfl⟩)
  · intro inv a
    rw [exact_marks law enum p]
    constructor
    · rintro ⟨M, m, rfl⟩
      exact inv M m
    · intro eq
      obtain ⟨M, m⟩ := consistent
      exact ⟨M, m, (inv M m).trans eq.symm⟩

/-- In Corollary 2 take D x to list exactly the cliques of H[C_x(H)]
without duplicates, including the empty clique. For Proposition 1 use
all subsets instead. Thus the factors are c_i or 2^k_i respectively. -/
def capacity (D : Catalog n) : List (Fin n) → Nat
  | [] => 1
  | x :: rest => (D x).length * capacity D rest

noncomputable def attempts (T : Local n) (H : PMG n) (D : Catalog n) :
    List (Fin n) → PMG n → Nat
  | [], _ => 0
  | x :: rest, G => (choices H D G x).length +
      ((children T H D G x).map fun J => attempts T H D rest J).sum

theorem child_bound (T : Local n) (H : PMG n) (D : Catalog n) (G : PMG n)
    (x : Fin n) : (children T H D G x).length ≤ (D x).length := by
  unfold children choices
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem leaf_bound (T : Local n) (H : PMG n) (D : Catalog n)
    (order : List (Fin n)) (G : PMG n) :
    (leaves T H D order G).length ≤ capacity D order := by
  induction order generalizing G with
  | nil => simp [leaves, capacity]
  | cons x rest ih =>
    rw [leaves, capacity]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (capacity D rest) (child_bound T H D G x))
    generalize children T H D G x = js
    induction js with
    | nil => simp
    | cons j js step =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add step (ih j)

theorem capacity_pos (nonempty : ∀ x, 0 < (D x).length) (order : List (Fin n)) :
    0 < capacity D order := by
  induction order with
  | nil => exact Nat.zero_lt_one
  | cons x rest ih => exact Nat.mul_pos (nonempty x) ih

/-- At most s C attempts across the entire recursion, including failed
tests and discarded updates. Nonemptiness follows from the empty subset. -/
theorem attempt_bound (T : Local n) (H : PMG n) (D : Catalog n)
    (nonempty : ∀ x, 0 < (D x).length) (order : List (Fin n)) (G : PMG n) :
    attempts T H D order G ≤ order.length * capacity D order := by
  induction order generalizing G with
  | nil => simp [attempts]
  | cons x rest ih =>
    rw [attempts, List.length_cons, Nat.succ_mul, Nat.add_comm, capacity]
    -- Put the cost of the children first on both sides.
    apply Nat.add_le_add
    · rw [Nat.mul_left_comm]
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (child_bound T H D G x))
      generalize children T H D G x = js
      induction js with
      | nil => simp
      | cons j js step =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add step (ih j)
    · have le : (choices H D G x).length ≤ (D x).length := List.length_filter_le _ _
      have h := Nat.mul_le_mul_left (D x).length (show 1 ≤ capacity D rest from
        capacity_pos nonempty rest)
      rw [Nat.mul_one] at h
      exact Nat.le_trans le h

/-- The list length is the clique count, with the empty clique included. -/
structure CliqueCatalog (H : PMG n) (D : Catalog n) : Prop where
  unique : ∀ x, (D x).Nodup
  members : ∀ x d, d ∈ D x ↔ SubsetAt H x d ∧ Clique H d

/-- Corollary 2, exact enumeration and combinatorial part of the cost bound. -/
theorem clique_search (law : LocalLaws T) (c : CliqueLaws T H)
    (catalog : CliqueCatalog H D) (p : Input T G H B xs) :
    (∀ x y b, Recorded (leaves T H D xs G) x y b ↔
      ∃ M, Target T G B M ∧ M x y = b) ∧
    (leaves T H D xs G).length ≤ capacity D xs ∧
    attempts T H D xs G ≤ xs.length * capacity D xs := by
  have enum := clique_subsets (D := D) c fun x d sub cl =>
    (catalog.members x d).mpr ⟨sub, cl⟩
  refine ⟨exact_marks law enum p, leaf_bound T H D xs G, attempt_bound T H D ?_ xs G⟩
  intro x
  have mem : (fun _ => false) ∈ D x := by
    apply (catalog.members x _).mpr
    constructor
    · intro y hy
      contradiction
    · intro u v hu
      contradiction
  cases h : D x with
  | nil => simp [h] at mem
  | cons d ds => simp

end
end OpenCausalScience.Papers.WangZhou2026.EndpointSearch
