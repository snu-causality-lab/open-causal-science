import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityPathList

/-! Turn a simple omission route of the ordinary projection into a physical full-DAG program. -/

namespace NPAdjustment.JointParity

open CtfLean.BowDownward CtfLean.WorldTerms
open NPAdjustment.FullDagRouting NPAdjustment.RestrictedBackdoorProjection

variable {Full : Type} {vis : Full → Prop} {g : Graph Full} {Noise : Full → Type}

def projectedDiagram (g : Graph Full) (vis : Full → Prop) : Diagram (Obs vis) where
  directed p x := ProjDirected g.parent vis p.val x.val
  bidirected p x := ProjBidirected g.parent vis p.val x.val

structure ProjectedLayout (g : Graph Full) (vis : Full → Prop) (Noise : Full → Type)
    (localBit : (v : Obs vis) → Noise v.val → Bool)
    (r w y : Obs vis) (inside : List (Obs vis)) where
  length : Nat
  forkCount : Nat
  forks : BidirectedWitnesses g vis (Fin forkCount)
  layout : Layout (projectionRoutes forks) Noise inside.length length
  reportSites_eq : layout.reporter = reportSites r inside
  outcome_eq : layout.suffix (Fin.last length) = y
  outcomeArm : ∀ i, Ancestor (projectedDiagram g vis).directed w (layout.suffix i)
  slots : Fin (inside.length + 1) ↪ Token vis (Fin forkCount)
  bits_eq : ∀ state i, layout.bits state i =
    Sum.elim (fun v => localBit v (state.1 v)) state.2 (slots i)

private theorem distinct_sites {r w y : Obs vis} (inside : List (Obs vis))
    (simple : (r :: inside).Nodup)
    (suffix : IndexedPath (projectedDiagram g vis).directed w y)
    (disjoint : ∀ z ∈ r :: inside, ¬ Ancestor (projectedDiagram g vis).directed w z) :
    Function.Injective (Sum.elim (reportSites r inside) suffix.site) := by
  rintro (i | i) (j | j) same
  · exact congrArg Sum.inl (reportSites_simple simple same)
  · change reportSites r inside i = suffix.site j at same
    exact (disjoint _ (reportSites_mem r inside i) (same.symm ▸ suffix.ancestor_at j)).elim
  · change suffix.site i = reportSites r inside j at same
    exact (disjoint _ (reportSites_mem r inside j) (same ▸ suffix.ancestor_at i)).elim
  · exact congrArg Sum.inr (suffix.simple same)

/-- The direct-parent, bidirected and parent-then-bidirected forms of the
omitted-variable route all install a parity witness program on the actual
latent projection, with distinct report and outcome-suffix sites. -/
theorem layout_of_projected_collider {r w y : Obs vis} {inside : List (Obs vis)}
    {ok : Obs vis → Prop} {first : Bool}
    (path : ColliderPath (projectedDiagram g vis) ok r first w true inside)
    (causal : Ancestor (projectedDiagram g vis).directed w y)
    (disjoint : ∀ z ∈ r :: inside, ¬ Ancestor (projectedDiagram g vis).directed w z)
    (localBit : (v : Obs vis) → Noise v.val → Bool) :
    Nonempty (ProjectedLayout g vis Noise localBit r w y inside) := by
  have ranked : ∀ {a b : Obs vis}, (projectedDiagram g vis).directed a b →
      g.rank a.val < g.rank b.val := fun h => (directed_arrives (projected_directed_port h)).rank_lt
  obtain ⟨suffix⟩ := ancestry_indexed (fun x => g.rank x.val) ranked causal
  have simple : (r :: inside).Nodup :=
    (List.nodup_append.mp (collider_path_sites_nodup path)).1
  have hs := distinct_sites inside simple suffix disjoint
  cases first with
  | true =>
    let forks : BidirectedWitnesses g vis (Fin (inside.length + 1)) :=
      projected_fork_ports (reportSites r inside) (afterReport r inside w)
        (report_afterReport_link (collider_spouse_list path))
    let d := projectionRoutes forks
    have hHead : d.shared 0 (reportSites r inside 0) := Or.inl rfl
    have hLeft (i : Fin inside.length) : d.shared i.castSucc (reportSites r inside i.succ) :=
      Or.inr (afterReport_beforeEnd r inside w i).symm
    have hRight (i : Fin inside.length) : d.shared i.succ (reportSites r inside i.succ) :=
      Or.inl rfl
    have hLast : d.shared (Fin.last inside.length) (suffix.site 0) :=
      Or.inr (suffix.starts.trans (afterReport_end r inside w).symm)
    let layout : Layout d Noise inside.length suffix.length :=
      spouseLayout (reportSites r inside) suffix.site hs id hHead hLeft hRight hLast
        (fun i => projected_directed_port (suffix.links i))
    let slots : Fin (inside.length + 1) ↪ Token vis (Fin (inside.length + 1)) :=
      ⟨Sum.inr, fun _ _ equality => Sum.inr.inj equality⟩
    refine ⟨⟨suffix.length, inside.length + 1, forks, layout, rfl, suffix.ends,
      suffix.ancestor_at, slots, ?_⟩⟩
    intro state i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [layout, spouseLayout, Layout.bits, Header.seed, Seed.bit, slots]; rfl
    · simp [layout, spouseLayout, Layout.bits, Seed.bit, slots]; rfl
  | false =>
    rcases collider_parent_list path with ⟨empty, arrow⟩ | ⟨c, rest, same, arrow, chain⟩
    · subst inside
      let forks : BidirectedWitnesses g vis (Fin 0) :=
        projected_fork_ports Fin.elim0 Fin.elim0 (fun i => i.elim0)
      let d := projectionRoutes forks
      have input : d.directed (reportSites r [] 0) (suffix.site 0) :=
        projected_directed_port (suffix.starts.symm ▸ arrow)
      let layout : Layout d Noise 0 suffix.length :=
        parentLayout (reportSites r []) suffix.site hs (localBit r) input
          (fun i => projected_directed_port (suffix.links i))
      let slots : Fin 1 ↪ Token vis (Fin 0) :=
        ⟨fun _ => .inl r, fun i j _ => Subsingleton.elim i j⟩
      refine ⟨⟨suffix.length, 0, forks, layout, rfl, suffix.ends, suffix.ancestor_at,
        slots, ?_⟩⟩
      intro state i
      refine Fin.cases ?_ (fun j => j.elim0) i
      simp [layout, parentLayout, Layout.bits, Header.seed, Seed.bit, slots, reportSites]; rfl
    · subst inside
      let forks : BidirectedWitnesses g vis (Fin (rest.length + 1)) :=
        projected_fork_ports (reportSites c rest) (afterReport c rest w)
          (report_afterReport_link chain)
      let d := projectionRoutes forks
      have hHead : d.directed (reportSites r (c :: rest) 0)
          (reportSites r (c :: rest) (0 : Fin (rest.length + 1)).succ) :=
        projected_directed_port arrow
      have hLeft (i : Fin rest.length) :
          d.shared i.castSucc (reportSites r (c :: rest) i.succ.succ) :=
        Or.inr (afterReport_beforeEnd c rest w i).symm
      have hRight (i : Fin (rest.length + 1)) :
          d.shared i (reportSites r (c :: rest) i.succ) := Or.inl rfl
      have hLast : d.shared (Fin.last rest.length) (suffix.site 0) :=
        Or.inr (suffix.starts.trans (afterReport_end c rest w).symm)
      let layout : Layout d Noise (rest.length + 1) suffix.length :=
        parentSpouseLayout (reportSites r (c :: rest)) suffix.site hs (localBit r) id
          hHead hLeft hRight hLast (fun i => projected_directed_port (suffix.links i))
      let slots : Fin (rest.length + 2) ↪ Token vis (Fin (rest.length + 1)) :=
        ⟨Fin.cases (Sum.inl r) Sum.inr, by
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun _ => rfl) (fun j' => ?_) j
            simp
          · refine Fin.cases ?_ (fun j' => ?_) j
            · simp
            · simp⟩
      refine ⟨⟨suffix.length, rest.length + 1, forks, layout, rfl, suffix.ends,
        suffix.ancestor_at, slots, ?_⟩⟩
      intro state i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [layout, parentSpouseLayout, Layout.bits, Header.seed, Seed.bit, slots, reportSites]; rfl
      · simp [layout, parentSpouseLayout, Layout.bits, Seed.bit, slots]; rfl

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.layout_of_projected_collider
