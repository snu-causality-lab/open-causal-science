import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteLists

namespace CtfLean.IntrinsicSinks

abbrev Vertices (V : Type) := V → Prop
abbrev Relation (V : Type) := V → V → Prop

structure Graph (V : Type) where
  directed : Relation V
  bidirected : Relation V

/-- Random set R identifies a CADMG under hard fixing in the ambient graph.
    Fixed vertices can still point to random vertices. -/
def arrow {V : Type} (G : Graph V) (R : Vertices V) (a b : V) : Prop :=
  G.directed a b ∧ R b

def biEdge {V : Type} (G : Graph V) (R : Vertices V) (a b : V) : Prop :=
  R a ∧ R b ∧ (G.bidirected a b ∨ G.bidirected b a)

inductive Walk {V : Type} (r : Relation V) : V → V → Prop
  | refl (a : V) : Walk r a a
  | tail : Walk r a b → r b c → Walk r a c

theorem Walk.no_outgoing {V : Type} {r : Relation V} {a b : V}
    (h : Walk r a b) (hs : ∀ c, ¬ r a c) : a = b := by
  induction h with
  | refl => rfl
  | tail _ hlast ih =>
    subst ih
    exact False.elim (hs _ hlast)

def Fixable {V : Type} (G : Graph V) (R : Vertices V) (a : V) : Prop :=
  R a ∧ ∀ ⦃b⦄, Walk (arrow G R) a b → Walk (biEdge G R) a b → a = b

def Sink {V : Type} (G : Graph V) (C : Vertices V) (a : V) : Prop :=
  ∀ b, C b → ¬ G.directed a b

theorem fixable_of_sink {V : Type} {G : Graph V} {C R : Vertices V} {a : V}
    (hR : ∀ ⦃v⦄, R v → C v) (ha : R a) (hs : Sink G C a) : Fixable G R a :=
  ⟨ha, by intro b hd _; exact hd.no_outgoing (fun v he => hs v (hR he.2) he.1)⟩

def erase {V : Type} (R : Vertices V) (x : V) : Vertices V :=
  fun v => R v ∧ v ≠ x

def eraseAll {V : Type} (R : Vertices V) (xs : List V) : Vertices V :=
  fun v => R v ∧ v ∉ xs

inductive FixSeq {V : Type} (G : Graph V) :
    Vertices V → List V → Vertices V → Prop
  | nil : FixSeq G R [] R
  | cons : Fixable G R x → FixSeq G (erase R x) xs S → FixSeq G R (x :: xs) S

theorem FixSeq.append {V : Type} {G : Graph V} {R S T : Vertices V} {xs ys : List V}
    (h₁ : FixSeq G R xs S) (h₂ : FixSeq G S ys T) : FixSeq G R (xs ++ ys) T := by
  induction h₁ with
  | nil => exact h₂
  | cons hfix _ ih => exact .cons hfix (ih h₂)

theorem sinkFixList {V : Type} {G : Graph V} {C : Vertices V} (R : Vertices V)
    (xs : List V) (hR : ∀ ⦃v⦄, R v → C v) (hn : xs.Nodup)
    (hS : ∀ x ∈ xs, R x ∧ Sink G C x) : FixSeq G R xs (eraseAll R xs) := by
  induction xs generalizing R with
  | nil =>
    have heq : eraseAll R [] = R := by
      funext v
      apply propext
      simp [eraseAll]
    rw [heq]
    exact .nil
  | cons x xs ih =>
    have hx := hS x (List.Mem.head _)
    have hn' := List.nodup_cons.mp hn
    have htail (v : V) (hv : v ∈ xs) : erase R x v ∧ Sink G C v := by
      have hv' := hS v (List.Mem.tail _ hv)
      exact ⟨⟨hv'.1, fun he => hn'.1 (he ▸ hv)⟩, hv'.2⟩
    have heq : eraseAll (erase R x) xs = eraseAll R (x :: xs) := by
      funext v
      apply propext
      constructor
      · rintro ⟨⟨hv, hne⟩, hnot⟩
        exact ⟨hv, fun hm => (List.mem_cons.mp hm).elim hne hnot⟩
      · rintro ⟨hv, hnot⟩
        exact ⟨⟨hv, fun he => hnot (List.mem_cons.mpr (Or.inl he))⟩,
          fun hm => hnot (List.Mem.tail _ hm)⟩
    rw [← heq]
    exact .cons (fixable_of_sink hR hx.1 hx.2)
      (ih (erase R x) (by intro _ hv; exact hR hv.1) hn'.2 htail)

def District {V : Type} (G : Graph V) (R C : Vertices V) : Prop :=
  ∃ a, R a ∧ ∀ b, C b ↔ R b ∧ Walk (biEdge G R) a b

def Intrinsic {V : Type} (G : Graph V) (R₀ C : Vertices V) : Prop :=
  ∃ xs R, FixSeq G R₀ xs R ∧ District G R C

theorem Walk.lift {V : Type} {r s : Relation V} {a b : V}
    (h : Walk r a b) (inc : ∀ ⦃x y⦄, r x y → s x y) : Walk s a b := by
  induction h with
  | refl => exact .refl _
  | tail _ he ih => exact .tail ih (inc he)

theorem Walk.trans {V : Type} {r : Relation V} {a b c : V}
    (h₁ : Walk r a b) (h₂ : Walk r b c) : Walk r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

theorem Walk.reverse {V : Type} {r : Relation V} {a b : V}
    (h : Walk r a b) (symm : ∀ ⦃x y⦄, r x y → r y x) : Walk r b a := by
  induction h with
  | refl => exact .refl _
  | tail _ he ih => exact (Walk.tail (Walk.refl _) (symm he)).trans ih

theorem Walk.rank_le {V : Type} {r : Relation V} {a b : V}
    (h : Walk r a b) (rank : V → Nat) (hr : ∀ ⦃x y⦄, r x y → rank x ≤ rank y) :
    rank a ≤ rank b := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ he ih => exact Nat.le_trans ih (hr he)

theorem Walk.rank_lt_of_ne {V : Type} {r : Relation V} {a b : V}
    (h : Walk r a b) (different : a ≠ b) (rank : V → Nat)
    (hr : ∀ ⦃x y⦄, r x y → rank x < rank y) : rank a < rank b := by
  cases h with
  | refl => exact (different rfl).elim
  | tail earlier edge =>
    exact Nat.lt_of_le_of_lt (earlier.rank_le rank (by intro _ _ h; exact Nat.le_of_lt (hr h))) (hr edge)

theorem arrow_walk_random {V : Type} {G : Graph V} {R : Vertices V} {a b : V}
    (ha : R a) (h : Walk (arrow G R) a b) : R b := by
  cases h with
  | refl => exact ha
  | tail _ he => exact he.2

theorem outside_stays_outside {V : Type} {G : Graph V} {R₀ R C : Vertices V}
    (hD : District G R₀ C) (hR : ∀ ⦃x⦄, R x → R₀ x)
    {a b : V} (ha : R a) (haout : ¬ C a) (h : Walk (biEdge G R) a b) : ¬ C b := by
  intro hb
  obtain ⟨root, _, hRoot⟩ := hD
  have hLift : Walk (biEdge G R₀) a b :=
    h.lift (by intro _ _ he; exact ⟨hR he.1, hR he.2.1, he.2.2⟩)
  have hReverse := hLift.reverse (by
    intro _ _ he
    exact ⟨he.2.1, he.1, he.2.2.symm⟩)
  exact haout ((hRoot a).mpr ⟨hR ha, ((hRoot b).mp hb).2.trans hReverse⟩)

theorem isolateDistrictAux {V : Type} {G : Graph V} {R₀ C : Vertices V}
    (hD : District G R₀ C) (rank : V → Nat)
    (hr : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (R : Vertices V) (xs : List V) (hR : ∀ ⦃x⦄, R x → R₀ x)
    (hC : ∀ ⦃x⦄, C x → R x)
    (hOut : ∀ x, x ∈ xs ↔ R x ∧ ¬ C x) (hn : xs.Nodup)
    (hOrder : xs.Pairwise (fun x y => rank y ≤ rank x)) : FixSeq G R xs C := by
  induction xs generalizing R with
  | nil =>
    classical
    have heq : R = C := by
      funext x
      apply propext
      refine ⟨fun hx => ?_, fun hx => hC hx⟩
      by_cases h : C x
      · exact h
      · exact False.elim (List.not_mem_nil ((hOut x).mpr ⟨hx, h⟩))
    rw [heq]
    exact .nil
  | cons x xs ih =>
    have hx := (hOut x).mp (List.Mem.head _)
    have hn' := List.nodup_cons.mp hn
    have hOrd := List.pairwise_cons.mp hOrder
    have hFix : Fixable G R x := ⟨hx.1, by
      intro y hDir hBi
      have hyR := arrow_walk_random hx.1 hDir
      have hyOut := outside_stays_outside hD hR hx.1 hx.2 hBi
      rcases List.mem_cons.mp ((hOut y).mpr ⟨hyR, hyOut⟩) with heq | hTail
      · exact heq.symm
      · exact False.elim (Nat.not_lt_of_ge (hOrd.1 y hTail)
          (hDir.rank_lt_of_ne (fun heq => hn'.1 (heq ▸ hTail)) rank (by intro _ _ he; exact hr he.1)))⟩
    refine .cons hFix (ih (erase R x) (by intro _ h; exact hR h.1)
      (by intro v hv; exact ⟨hC hv, fun h => hx.2 (h ▸ hv)⟩) ?_ hn'.2 hOrd.2)
    intro v
    constructor
    · intro hv
      have hvr := (hOut v).mp (List.Mem.tail _ hv)
      exact ⟨⟨hvr.1, fun heq => hn'.1 (heq ▸ hv)⟩, hvr.2⟩
    · rintro ⟨⟨hv, hne⟩, hnot⟩
      exact (List.mem_cons.mp ((hOut v).mpr ⟨hv, hnot⟩)).resolve_left hne

/-- Fix precisely the vertices outside a district, in decreasing topological rank. -/
theorem isolateDistrict {V : Type} {G : Graph V} {R C : Vertices V}
    (hD : District G R C) (rank : V → Nat)
    (hr : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (xs : List V) (hOut : ∀ x, x ∈ xs ↔ R x ∧ ¬ C x)
    (hn : xs.Nodup) (hOrder : xs.Pairwise (fun x y => rank y ≤ rank x)) : FixSeq G R xs C := by
  refine isolateDistrictAux hD rank hr R xs (by intro _ h; exact h) ?_ hOut hn hOrder
  intro v hv
  obtain ⟨a, _, hD⟩ := hD
  exact ((hD v).mp hv).1

/-- Once the component has been isolated as the random set, fix any sequence
    of its directed sinks. Each surviving component is intrinsic in R₀. -/
theorem intrinsic_after_fixing_sinks {V : Type} {G : Graph V}
    {R₀ C D : Vertices V} {initialFixes sinks : List V}
    (hIso : FixSeq G R₀ initialFixes C) (hn : sinks.Nodup)
    (hS : ∀ x ∈ sinks, C x ∧ Sink G C x)
    (hD : District G (eraseAll C sinks) D) : Intrinsic G R₀ D :=
  ⟨initialFixes ++ sinks, eraseAll C sinks,
    hIso.append (sinkFixList C sinks (by intro _ hv; exact hv) hn hS), hD⟩

/-- The graph closure used in source reconstruction, with an explicit topological
    rank and list of the vertices that must be fixed to isolate the starting district. -/
theorem intrinsic_after_district_sinks {V : Type} {G : Graph V}
    {R₀ R C D : Vertices V} {initialFixes outside sinks : List V}
    (hStart : FixSeq G R₀ initialFixes R) (hDist : District G R C) (rank : V → Nat)
    (hr : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (hOut : ∀ x, x ∈ outside ↔ R x ∧ ¬ C x)
    (hnOut : outside.Nodup) (hOrder : outside.Pairwise (fun x y => rank y ≤ rank x))
    (hnSink : sinks.Nodup) (hSink : ∀ x ∈ sinks, C x ∧ Sink G C x)
    (hEnd : District G (eraseAll C sinks) D) : Intrinsic G R₀ D :=
  intrinsic_after_fixing_sinks
    (hStart.append (isolateDistrict hDist rank hr outside hOut hnOut hOrder)) hnSink hSink hEnd

/-- A finite ambient vertex set supplies the fixing order. -/
theorem exists_isolating_sequence {V : Type} {G : Graph V} {R C : Vertices V}
    (district : District G R C) (rank : V → Nat)
    (increases : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (vertices : List V) (all : ∀ x, x ∈ vertices) :
    ∃ order, FixSeq G R order C := by
  obtain ⟨order, distinct, ranked, covers⟩ :=
    FiniteLists.ranked_selection vertices all (fun x => R x ∧ ¬ C x) rank
  exact ⟨order, isolateDistrict district rank increases order covers distinct ranked⟩

theorem intrinsic_after_district_sinks_of_finite {V : Type} {G : Graph V}
    {initial current component remaining : Vertices V} {before sinks : List V}
    (reached : FixSeq G initial before current) (district : District G current component)
    (rank : V → Nat) (increases : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (vertices : List V) (all : ∀ x, x ∈ vertices) (distinctSinks : sinks.Nodup)
    (sinksValid : ∀ x ∈ sinks, component x ∧ Sink G component x)
    (remainingDistrict : District G (eraseAll component sinks) remaining) :
    Intrinsic G initial remaining := by
  obtain ⟨order, isolates⟩ := exists_isolating_sequence district rank increases vertices all
  exact intrinsic_after_fixing_sinks (reached.append isolates) distinctSinks sinksValid remainingDistrict

/-- Fixability makes a vertex a directed sink inside its own district,
even if it has directed children in other districts. -/
theorem fixable_is_sink_inside_district {V : Type} {G : Graph V} {R C : Vertices V}
    {x : V} (fixable : Fixable G R x) (district : District G R C) (inside : C x)
    (rank : V → Nat) (increases : ∀ ⦃a b⦄, G.directed a b → rank a < rank b) :
    Sink G C x := by
  intro y hy edge
  obtain ⟨root, _, members⟩ := district
  have connected : Walk (biEdge G R) x y :=
    (((members x).mp inside).2.reverse (by
      intro _ _ he
      exact ⟨he.2.1, he.1, he.2.2.symm⟩)).trans ((members y).mp hy).2
  have descends : Walk (arrow G R) x y := .tail (.refl x) ⟨edge, ((members y).mp hy).1⟩
  have same := fixable.2 descends connected
  exact (Nat.ne_of_lt (increases edge)) (congrArg rank same)

theorem district_after_fixing_subset_old {V : Type} {G : Graph V} {R D : Vertices V}
    (fixed : V) (after : District G (erase R fixed) D) :
    ∃ C, District G R C ∧ ∀ v, D v → C v := by
  obtain ⟨root, rootRetained, members⟩ := after
  refine ⟨fun v => R v ∧ Walk (biEdge G R) root v, ⟨root, rootRetained.1, fun _ => Iff.rfl⟩, ?_⟩
  intro v hv
  have h := (members v).mp hv
  exact ⟨h.1.1, h.2.lift (by intro _ _ edge; exact ⟨edge.1.1, edge.2.1.1, edge.2.2⟩)⟩

#print axioms fixable_of_sink
#print axioms isolateDistrict
#print axioms exists_isolating_sequence
#print axioms intrinsic_after_fixing_sinks
#print axioms intrinsic_after_district_sinks_of_finite
#print axioms fixable_is_sink_inside_district
#print axioms district_after_fixing_subset_old

end CtfLean.IntrinsicSinks
