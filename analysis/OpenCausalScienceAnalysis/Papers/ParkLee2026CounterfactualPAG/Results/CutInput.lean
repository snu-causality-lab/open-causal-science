import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutComplete
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutTables
/-! Instantiation of the sequence table with the original PAG's circle
buckets and the full set of perfect elimination orders. -/
noncomputable section
namespace CtfLean.CutGeometry.Frame
open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection CtfLean.CutTerms
open Mec.CtfMec.CutSequence Mec.CtfMec.CutPaths Mec.CtfMec.CutPeel
open Mec.CtfMec.CutCompressed Mec.CtfMec.CutTables
open BowDownward LatentProjection PAGStandardAugmentation PAGRootedCompletion
open PAGRootedBucketOrientation PAGBucketElimination PAGBucketReachability
open PAGVisibleColliderTransfer PAGParallelOrientedRows
open scoped Classical
variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {s : Plan q} {R : Diagram (Fin n)}
variable {b : Fin n → B} (F : Frame R b)

def adj (_ : Frame R b) (a : B) (u v : Fin n) :=
  b u = a ∧ b v = a ∧ possibleParent R u v

def rev (a : B) := (Finset.univ.sup fun v => F.rank (b v)) - F.rank a

private theorem at_rank {p x} (edge : possibleParent R p x) (out : b p ≠ b x) :
    F.rev (b x) < F.rev (b p) := by
  have lt := F.before _ _ edge out
  have bound := Finset.le_sup (f := fun v => F.rank (b v)) (Finset.mem_univ x)
  unfold rev
  omega

theorem seed : Nonempty F.Order :=
  rooted_elimination_exists_from_simplicial_vertices F.simplicial
    (show OneSourcePerBucket b (fun _ => False) from fun _ _ h => h.elim)

private theorem replace_order (a : B) (d : F.Order) (r : Fin n → ℕ)
    (inj : ∀ u v, b u = a → b v = a → r u = r v → u = v)
    (clique : ∀ x y z, b x = a → b y = a → b z = a →
      possibleParent R x z → possibleParent R y z → r z < r x → r z < r y →
      x ≠ y → possibleParent R x y) :
    ∃ e : F.Order, ∀ v, e.position v = if b v = a then r v else d.position v := by
  let f := fun v => if b v = a then r v else d.position v
  refine ⟨⟨f,Finset.univ.sup f + 1,fun x => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x)),
    ?_,fun _ _ h => h.elim,?_⟩,fun _ => rfl⟩
  · intro x y same equal
    by_cases h : b y = a
    · exact inj x y (same.trans h) h (by simpa [f,same,h] using equal)
    · exact d.strictWithin x y same (by simpa [f,same,h] using equal)
  · intro x y z hx hy px py lx ly
    by_cases h : b z = a
    · simp only [f,hx,hy,h,ite_true] at lx ly
      exact clique _ _ _ (hx.trans h) (hy.trans h) h px py lx ly
    · simp [f,hx,hy,h] at lx ly
      exact d.laterNeighborsAdjacent _ _ _ hx hy px py lx ly

theorem layout (F : Frame R q.bucket) : Layout q F.H F.rev := by
  constructor
  · intro d w p hp out
    exact F.at_rank ((parent_mem _).mp hp).1 out
  · intro d e w p hp out
    exact (parent_mem _).mpr ⟨((parent_mem _).mp hp).1,.inl out⟩
  · intro a d e
    obtain ⟨g,fg⟩ := F.replace_order a e d.position
      (fun u v hu hv => d.strictWithin u v (hu.trans hv.symm))
      (fun x y z hx hy hz => d.laterNeighborsAdjacent x y z (hx.trans hz.symm) (hy.trans hz.symm))
    have same (w) (k : F.Order) (agree : ∀ v, q.bucket v = q.bucket w → g.position v = k.position v) :
        F.H g w = F.H k w := by
      ext p
      simp only [H,parent_mem]
      change parentFromElimination g p w ↔ parentFromElimination k p w
      by_cases h : q.bucket p = q.bucket w
      · simp only [parentFromElimination,agree p h,agree w rfl]
      · simp [parentFromElimination,h]
    refine ⟨g,fun w hw => same w d (fun v hv => by simp [fg,hv,hw]),?_⟩
    intro w later
    have h : q.bucket w ≠ a := fun e => (Nat.ne_of_lt later) (congrArg F.rev e)
    exact same w e (fun v hv => by simp [fg,hv,h])

private def inject (r : Fin n → ℕ) (x : Fin n) := r x * n + x.val

private theorem inject_lt {r : Fin n → ℕ} {x y} (lt : r x < r y) : inject r x < inject r y := by
  have h := Nat.mul_le_mul_right n (show r x + 1 ≤ r y from lt)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold inject
  omega

private theorem inject_inj (r : Fin n → ℕ) : Function.Injective (inject r) := by
  intro x y same
  rcases lt_trichotomy (r x) (r y) with lt|eq|gt
  · exact (Nat.ne_of_lt (inject_lt lt) same).elim
  · unfold inject at same
    rw [eq] at same
    exact Fin.ext (Nat.add_left_cancel same)
  · exact (Nat.ne_of_lt (inject_lt gt) same.symm).elim

theorem tableGraph (F : Frame R q.bucket) (a : B) : Graph q F.H a (F.adj a) := by
  have proj (d : F.Order) : ∃ r, Perfect (F.adj a) ∅ r ∧ Represents q a (F.adj a) (F.H d) r := by
    have lt (x y : Fin n) (h : q.bucket x = q.bucket y) :
        inject d.position x < inject d.position y ↔ d.position x < d.position y := by
      refine ⟨fun e => ?_,inject_lt⟩
      rcases lt_trichotomy (d.position x) (d.position y) with l|eq|g
      · exact l
      · exact (Nat.ne_of_lt e (congrArg _ (d.strictWithin x y h eq))).elim
      · exact (Nat.lt_asymm e (inject_lt g)).elim
    refine ⟨inject d.position,⟨inject_inj _,?_⟩,?_⟩
    · rintro z x y _ _ _ zx zy ⟨hx,hz,px⟩ ⟨hy,_,py⟩ ne
      have xz := hx.trans hz.symm
      have yz := hy.trans hz.symm
      exact ⟨hx,hy,d.laterNeighborsAdjacent x y z xz yz px py
        ((lt z x xz.symm).mp zx) ((lt z y yz.symm).mp zy) ne⟩
    · intro x y hx hy
      rw [H,parent_mem]
      change parentFromElimination d x y ↔ _
      simp [parentFromElimination,forward,adj,hx,hy,lt y x (hy.trans hx.symm)]
  obtain ⟨d⟩ := F.seed
  obtain ⟨r,pf,_⟩ := proj d
  refine ⟨fun x y h => ⟨h.2.1,h.1,F.symmetric (h.1.trans h.2.1.symm) h.2.2⟩,
    fun x h => ?_,fun _ _ h => ⟨h.1,h.2.1⟩,⟨r,pf⟩,proj,?_⟩
  · exact ((F.oriented d).internal x x rfl h.2.2).elim
      (fun e => Nat.lt_irrefl _ ((F.graph d).parentBefore e))
      (fun e => Nat.lt_irrefl _ ((F.graph d).parentBefore e))
  · intro t perfect
    obtain ⟨e,fe⟩ := F.replace_order a d t (fun _ _ _ _ eq => perfect.inj eq)
      (fun x y z hx hy hz px py lx ly ne =>
        (perfect.clique z x y (by simp) (by simp) (by simp) lx ly
          ⟨hx,hz,px⟩ ⟨hy,hz,py⟩ ne).2.2)
    refine ⟨e,?_⟩
    intro x y hx hy
    rw [H,parent_mem]
    change parentFromElimination e x y ↔ _
    simp [parentFromElimination,forward,adj,hx,hy,fe]

theorem table (F : Frame R q.bucket) {L : Labels I n} (norm : ∀ a, Normal q s (F.adj a) L) :
    Input q s F.H F.adj L F.rev := by
  refine ⟨F.layout,F.tableGraph,norm,?_⟩
  intro i p edge
  obtain ⟨e⟩ := rooted_elimination_exists_from_simplicial_vertices F.simplicial
    (singleton_one_per_bucket q.bucket p)
  let d : F.Order := ⟨e.position,e.width,e.bounded,e.strictWithin,fun _ _ h => h.elim,
    e.laterNeighborsAdjacent⟩
  have same := edge.1.trans edge.2.1.symm
  have arrow := ((F.oriented e).internal p _ same edge.2.2).resolve_right
    ((F.oriented e).chosenSource _ p rfl same.symm)
  exact ⟨d,(parent_mem _).mpr arrow⟩

#print axioms layout
#print axioms tableGraph
#print axioms table
end CtfLean.CutGeometry.Frame
