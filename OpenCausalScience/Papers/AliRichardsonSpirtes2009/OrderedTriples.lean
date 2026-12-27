module
public import OpenCausalScience.Papers.Zhang2008OrientationRules.DiscriminatingPaths

/-! # Transfer of ordered triples between equivalent MAGs

Ali, Richardson and Spirtes (2009), Definition 3.11, Lemmas 3.9–3.10 and
Proposition 3.12 and Lemma 3.13. The order is encoded by a cumulative bound. Having order
exactly k means belonging to the k-th bound and to no smaller one.
Source: https://doi.org/10.1214/08-AOS626
-/

namespace OpenCausalScience.Papers.AliRichardsonSpirtes2009.OrderedTriples

open MarkedGraph
open Zhang2008OrientationRules.Orientations (AncestralMarks Directed)
open Zhang2008OrientationRules.DiscriminatingPaths
  (DiscriminatingPrefix collider_iff_outside_separator)

@[expose] public section

variable {n : Nat}

abbrev TriplePredicate (n : Nat) := Fin n → Fin n → Fin n → Prop

def UnshieldedTriple (G : MarkedGraph n) (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.adjacent a b = true ∧
    G.adjacent b c = true ∧ G.adjacent a c = false

/-- The earlier colliders on a discriminating prefix have the designated
prior orders. -/
inductive OrderedPrefix (G : MarkedGraph n) (prior : TriplePredicate n)
    (source target : Fin n) : List (Fin n) → Fin n → Fin n → Prop where
  | initial {v : Fin n} : G.adjacent source v = true →
      OrderedPrefix G prior source target [] source v
  | extend {earlier : List (Fin n)} {u v w : Fin n} :
      OrderedPrefix G prior source target earlier u v →
      G.collider u v w = true → prior u v w → Directed G v target →
      G.adjacent v w = true →
      OrderedPrefix G prior source target (earlier ++ [u]) v w

theorem OrderedPrefix.discriminating {G : MarkedGraph n} {prior : TriplePredicate n}
    {source target a b : Fin n} {earlier : List (Fin n)}
    (path : OrderedPrefix G prior source target earlier a b) :
    DiscriminatingPrefix G source target earlier a b := by
  induction path with
  | initial edge => exact .initial edge
  | extend _ collider _ parent next ih => exact .extend ih collider parent next

private theorem directed_of_collider_and_noncollider {G : MarkedGraph n}
    (ancestral : AncestralMarks G) {u v w target : Fin n}
    (collider : G.collider u v w = true) (noncollider : G.collider u v target = false)
    (adjacent : G.adjacent v target = true) : Directed G v target := by
  have head : G.arrowheadAt v u = true :=
    (Bool.and_eq_true_iff.mp collider).1
  have tail : G.arrowheadAt v target = false := by
    simpa [MarkedGraph.collider, head] using noncollider
  obtain ⟨⟨near, far⟩, marks⟩ := Option.isSome_iff_exists.mp adjacent
  cases near with
  | true => simp [MarkedGraph.arrowheadAt, marks] at tail
  | false =>
      cases far with
      | true => exact marks
      | false => exact (Bool.noConfusion
          ((ancestral.no_head_at_undirected marks (w := u)).symm.trans head))

private theorem OrderedPrefix.transfer_of_truncations {G H : MarkedGraph n}
    {priorG priorH : TriplePredicate n} {source target a b : Fin n}
    {earlier : List (Fin n)} (path : OrderedPrefix G priorG source target earlier a b)
    (simple : (earlier ++ [a, b, target]).Nodup)
    (same : ∀ v w, G.adjacent v w = H.adjacent v w)
    (ancestral : AncestralMarks H)
    (preserves : ∀ u v w, priorG u v w → G.collider u v w = true →
      priorH u v w ∧ H.collider u v w = true)
    (truncated : ∀ {u v : Fin n} {short : List (Fin n)},
      OrderedPrefix G priorG source target short u v →
      OrderedPrefix H priorH source target short u v →
      (short ++ [u, v, target]).Nodup → Directed G v target →
      H.adjacent v target = true → H.collider u v target = false) :
    OrderedPrefix H priorH source target earlier a b := by
  induction path with
  | initial edge => exact .initial ((same _ _).symm.trans edge)
  | @extend earlier u v w before collider lower parent next ih =>
      have simpleBefore : (earlier ++ [u, v, target]).Nodup := by
        have sublist : (earlier ++ [u, v, target]).Sublist
            ((earlier ++ [u]) ++ [v, w, target]) := by
          rw [List.append_assoc]
          exact (((List.Sublist.refl [target]).cons w).cons_cons v).cons_cons u
            |>.append_left earlier
        exact sublist.nodup simple
      have transferred := ih simpleBefore
      have gAdjacent : G.adjacent v target = true := by
        change G.marks v target = some (false, true) at parent
        simp [MarkedGraph.adjacent, parent]
      have hAdjacent : H.adjacent v target = true := (same _ _).symm.trans gAdjacent
      have hNoncollider := truncated before transferred simpleBefore parent hAdjacent
      obtain ⟨lowerH, colliderH⟩ := preserves u v w lower collider
      exact .extend transferred colliderH lowerH
        (directed_of_collider_and_noncollider ancestral colliderH hNoncollider hAdjacent)
        ((same _ _).symm.trans next)

/-- Lemma 3.10, expressed for a prefix whose earlier colliders are
preserved. The same separating set at the endpoints forces each
truncated triple to be a noncollider, in order from the source. -/
theorem OrderedPrefix.transfer {G H : MarkedGraph n}
    {priorG priorH : TriplePredicate n} {source target a b : Fin n}
    {earlier : List (Fin n)} (path : OrderedPrefix G priorG source target earlier a b)
    (simple : (earlier ++ [a, b, target]).Nodup)
    (same : ∀ v w, G.adjacent v w = H.adjacent v w)
    (ancestral : AncestralMarks H) {cond : BitVec n}
    (gSep : G.MSeparated source target cond) (hSep : H.MSeparated source target cond)
    (preserves : ∀ u v w, priorG u v w → G.collider u v w = true →
      priorH u v w ∧ H.collider u v w = true) :
    OrderedPrefix H priorH source target earlier a b := by
  apply path.transfer_of_truncations simple same ancestral preserves
  intro u v short before after simpleBefore parent hAdjacent
  change G.marks v target = some (false, true) at parent
  have gAdjacent : G.adjacent v target = true := by simp [MarkedGraph.adjacent, parent]
  have gNoncollider : G.collider u v target = false := by
    simp [MarkedGraph.collider, MarkedGraph.arrowheadAt, parent]
  have gOutside := collider_iff_outside_separator before.discriminating
    simpleBefore gAdjacent gSep
  have hOutside := collider_iff_outside_separator after.discriminating
    simpleBefore hAdjacent hSep
  cases status : H.collider u v target with
  | false => rfl
  | true =>
      have outside := hOutside.mp status
      simp [gNoncollider, outside] at gOutside

def DiscriminatedBy (G : MarkedGraph n) (prior : TriplePredicate n) (a b c : Fin n) : Prop :=
  ∃ (source : Fin n) (earlier : List (Fin n)), source ≠ c ∧ earlier ≠ [] ∧
    G.adjacent source c = false ∧ (earlier ++ [a, b, c]).Nodup ∧
    OrderedPrefix G prior source c earlier a b ∧ G.adjacent b c = true

def OrderAtMost (G : MarkedGraph n) : Nat → TriplePredicate n
  | 0 => UnshieldedTriple G
  | k + 1 => fun a b c => OrderAtMost G k a b c ∨
      DiscriminatedBy G (OrderAtMost G k) a b c ∨
      DiscriminatedBy G (OrderAtMost G k) c b a

def HasOrder (G : MarkedGraph n) (k : Nat) (a b c : Fin n) : Prop :=
  OrderAtMost G k a b c ∧ ∀ j < k, ¬ OrderAtMost G j a b c

private theorem collider_reverse (G : MarkedGraph n) (a b c : Fin n) :
    G.collider a b c = G.collider c b a := by
  simp [MarkedGraph.collider, Bool.and_comm]

private theorem transfer_discriminated {G H : MarkedGraph n}
    {priorG priorH : TriplePredicate n} {a b c : Fin n}
    (gMax : G.HasSeparators) (eqv : G.SameSeparations H)
    (same : ∀ v w, G.adjacent v w = H.adjacent v w) (ancestral : AncestralMarks H)
    (preserves : ∀ u v w, priorG u v w → G.collider u v w = true →
      priorH u v w ∧ H.collider u v w = true)
    (witness : DiscriminatedBy G priorG a b c) :
    DiscriminatedBy H priorH a b c ∧ G.collider a b c = H.collider a b c := by
  obtain ⟨source, earlier, distinct, nonempty, absent, simple, gp, gLast⟩ := witness
  obtain ⟨cond, legal, gSep⟩ := gMax source c distinct absent
  have hSep := (eqv source c cond legal).mp gSep
  have hp := gp.transfer simple same ancestral gSep hSep preserves
  have hLast := (same b c).symm.trans gLast
  refine ⟨⟨source, earlier, distinct, nonempty, (same source c).symm.trans absent,
    simple, hp, hLast⟩, ?_⟩
  have gStatus := collider_iff_outside_separator gp.discriminating simple gLast gSep
  have hStatus := collider_iff_outside_separator hp.discriminating simple hLast hSep
  exact Bool.eq_iff_iff.mpr (gStatus.trans hStatus.symm)

/-- Proposition 3.12, first in its cumulative form. Given Markov
equivalence, each bounded order transfers and the middle collider
status is unchanged. -/
theorem order_at_most_transfer {G H : MarkedGraph n}
    (gMax : G.HasSeparators) (hMax : H.HasSeparators)
    (eqv : G.SameSeparations H) (ancestral : AncestralMarks H)
    (k : Nat) {a b c : Fin n} (ordered : OrderAtMost G k a b c) :
    OrderAtMost H k a b c ∧ G.collider a b c = H.collider a b c := by
  have same := OpenCausalScience.AliRichardsonSpirtes2009.equivalent_adjacencies gMax hMax eqv
  induction k generalizing a b c with
  | zero =>
      obtain ⟨ab, ac, bc, first, second, absent⟩ := ordered
      have hFirst := (same a b).symm.trans first
      have hSecond := (same b c).symm.trans second
      have hAbsent := (same a c).symm.trans absent
      refine ⟨⟨ab, ac, bc, hFirst, hSecond, hAbsent⟩, ?_⟩
      have move := OpenCausalScience.AliRichardsonSpirtes2009.equivalent_unshielded_colliders
        gMax hMax eqv a b c
      apply Bool.eq_iff_iff.mpr
      simpa [MarkedGraph.UnshieldedCollider, ab, ac, bc, first, second, absent,
        hFirst, hSecond, hAbsent] using move
  | succ k ih =>
      have preserves : ∀ u v w, OrderAtMost G k u v w → G.collider u v w = true →
          OrderAtMost H k u v w ∧ H.collider u v w = true := by
        intro u v w prior isCollider
        obtain ⟨priorH, status⟩ := ih prior
        exact ⟨priorH, status.symm.trans isCollider⟩
      rcases ordered with prior | witness | witness
      · obtain ⟨priorH, status⟩ := ih prior
        exact ⟨Or.inl priorH, status⟩
      · obtain ⟨h, status⟩ := transfer_discriminated gMax eqv same ancestral preserves witness
        exact ⟨Or.inr (Or.inl h), status⟩
      · obtain ⟨h, status⟩ := transfer_discriminated gMax eqv same ancestral preserves witness
        exact ⟨Or.inr (Or.inr h),
          (collider_reverse G a b c).trans (status.trans (collider_reverse H c b a))⟩

theorem same_order_and_collider {G H : MarkedGraph n}
    (gMax : G.HasSeparators) (hMax : H.HasSeparators)
    (eqv : G.SameSeparations H) (gAncestral : AncestralMarks G)
    (hAncestral : AncestralMarks H)
    (k : Nat) {a b c : Fin n} (ordered : HasOrder G k a b c) :
    HasOrder H k a b c ∧ G.collider a b c = H.collider a b c := by
  obtain ⟨upper, same⟩ := order_at_most_transfer gMax hMax eqv hAncestral k ordered.1
  refine ⟨⟨upper, ?_⟩, same⟩
  intro j lower earlier
  have inverse : H.SameSeparations G := fun s t cond legal => (eqv s t cond legal).symm
  exact ordered.2 j lower
    (order_at_most_transfer hMax gMax inverse gAncestral j earlier).1

def OrderedCollidersContained (G H : MarkedGraph n) : Prop :=
  ∀ k a b c, OrderAtMost G k a b c → G.collider a b c = true →
    H.collider a b c = true

private theorem OrderedPrefix.starts {G : MarkedGraph n}
    {prior : TriplePredicate n} {source target u v : Fin n} {earlier : List (Fin n)}
    (path : OrderedPrefix G prior source target earlier u v) :
    (earlier ++ [u, v]).head? = some source := by
  induction path with
  | initial => rfl
  | @extend earlier u v w before _ _ _ _ ih =>
      have sameHead : (earlier ++ [u, v, w]).head? = (earlier ++ [u, v]).head? := by
        cases earlier <;> rfl
      simpa [List.append_assoc, sameHead] using ih

private theorem OrderedPrefix.last_edge {G : MarkedGraph n}
    {prior : TriplePredicate n} {source target u v : Fin n} {earlier : List (Fin n)}
    (path : OrderedPrefix G prior source target earlier u v) : G.adjacent u v = true := by
  cases path with
  | initial edge => exact edge
  | extend _ _ _ _ edge => exact edge

private theorem transfer_discriminated_of_containment {G H : MarkedGraph n}
    {k : Nat} {a b c : Fin n} (same : ∀ u v, G.adjacent u v = H.adjacent u v)
    (ancestral : AncestralMarks H) (back : OrderedCollidersContained H G)
    (preserves : ∀ u v w, OrderAtMost G k u v w → G.collider u v w = true →
      OrderAtMost H k u v w ∧ H.collider u v w = true)
    (witness : DiscriminatedBy G (OrderAtMost G k) a b c) :
    DiscriminatedBy H (OrderAtMost H k) a b c := by
  obtain ⟨source, earlier, distinct, nonempty, absent, simple, gp, gLast⟩ := witness
  have hAbsent := (same source c).symm.trans absent
  have hp : OrderedPrefix H (OrderAtMost H k) source c earlier a b := by
    apply gp.transfer_of_truncations simple same ancestral preserves
    intro u v short _ after shortSimple parent hAdjacent
    change G.marks v c = some (false, true) at parent
    have noncollider : G.collider u v c = false := by
      simp [MarkedGraph.collider, MarkedGraph.arrowheadAt, parent]
    cases status : H.collider u v c with
    | false => rfl
    | true =>
        have inG : G.collider u v c = true := by
          by_cases base : short = []
          · have start := after.starts
            have uSource : u = source := by simpa [base] using start
            have first := after.last_edge
            have simpleTriple : ([u, v, c] : List (Fin n)).Nodup := by
              simpa only [base, List.nil_append] using shortSimple
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or, List.nodup_nil, and_true] at simpleTriple
            have baseOrder : OrderAtMost H 0 u v c :=
              ⟨simpleTriple.1.1, simpleTriple.1.2, simpleTriple.2.1,
                first, hAdjacent, uSource.symm ▸ hAbsent⟩
            exact back 0 u v c baseOrder status
          · have laterOrder : OrderAtMost H (k + 1) u v c :=
              Or.inr (Or.inl ⟨source, short, distinct, base, hAbsent, shortSimple, after, hAdjacent⟩)
            exact back (k + 1) u v c laterOrder status
        simp [noncollider] at inG
  exact ⟨source, earlier, distinct, nonempty, hAbsent, simple, hp, (same b c).symm.trans gLast⟩

/-- Lemma 3.13 at cumulative bounds. Matching adjacencies and mutual
containment of ordered colliders suffice without assuming that the two
graphs' separation relations agree. -/
theorem order_at_most_transfer_of_containment {G H : MarkedGraph n}
    (same : ∀ v w, G.adjacent v w = H.adjacent v w) (ancestral : AncestralMarks H)
    (forward : OrderedCollidersContained G H) (back : OrderedCollidersContained H G)
    (k : Nat) {a b c : Fin n} (ordered : OrderAtMost G k a b c) :
    OrderAtMost H k a b c ∧ G.collider a b c = H.collider a b c := by
  suffices transfer : OrderAtMost H k a b c by
    exact ⟨transfer, Bool.eq_iff_iff.mpr
      ⟨forward k a b c ordered, back k a b c transfer⟩⟩
  induction k generalizing a b c with
  | zero =>
      obtain ⟨ab, ac, bc, first, second, absent⟩ := ordered
      exact ⟨ab, ac, bc, (same a b).symm.trans first, (same b c).symm.trans second,
        (same a c).symm.trans absent⟩
  | succ k ih =>
      have preserves : ∀ u v w, OrderAtMost G k u v w → G.collider u v w = true →
          OrderAtMost H k u v w ∧ H.collider u v w = true :=
        fun u v w prior col => ⟨ih prior, forward k u v w prior col⟩
      rcases ordered with prior | witness | witness
      · exact Or.inl (ih prior)
      · exact Or.inr (Or.inl (transfer_discriminated_of_containment same ancestral back preserves witness))
      · exact Or.inr (Or.inr (transfer_discriminated_of_containment same ancestral back preserves witness))

theorem same_order_and_collider_of_containment {G H : MarkedGraph n}
    (same : ∀ v w, G.adjacent v w = H.adjacent v w)
    (gAncestral : AncestralMarks G) (hAncestral : AncestralMarks H)
    (forward : OrderedCollidersContained G H) (back : OrderedCollidersContained H G)
    (k : Nat) {a b c : Fin n} (ordered : HasOrder G k a b c) :
    HasOrder H k a b c ∧ G.collider a b c = H.collider a b c := by
  obtain ⟨upper, status⟩ := order_at_most_transfer_of_containment
    same hAncestral forward back k ordered.1
  refine ⟨⟨upper, ?_⟩, status⟩
  intro j lower earlier
  exact ordered.2 j lower (order_at_most_transfer_of_containment
    (fun v w => (same v w).symm) gAncestral back forward j earlier).1

end
end OpenCausalScience.Papers.AliRichardsonSpirtes2009.OrderedTriples
