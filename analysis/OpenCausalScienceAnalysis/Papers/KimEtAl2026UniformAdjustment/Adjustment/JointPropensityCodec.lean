import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagRowFactorization

/-! Change vertex alphabets by encoding each local update and decoding
actual parent states. A decoder must preserve the old state only at a
vertex that supplies a parent input. Sinks may discard unused slots. -/

namespace NPAdjustment.JointPropensity.Codec

open CtfLean.WorldTerms NPAdjustment.FullDagRouting

variable {V : Type} {Old New U : V → Type} {g : Graph V}

def recodeStep (step : LocalStep g Old U)
    (encode : ∀ v, Old v → New v) (decode : ∀ v, New v → Old v) : LocalStep g New U :=
  fun v noise parents => encode v (step v noise (fun p arrow => decode p (parents p arrow)))

abbrev observational (step : LocalStep g Old U) (noise : ∀ v, U v) (v : V) : Old v :=
  runHard (localStepModel step) noise (fun _ => none) v

/-- For the same local noise, the recoded full-DAG model produces exactly
the encoded original response. The local round trip is required only of
actual parent values, so observed treatment sinks may discard slots that
no mechanism can read. -/
theorem recode_observational (step : LocalStep g Old U)
    (encode : ∀ v, Old v → New v) (decode : ∀ v, New v → Old v)
    (noise : ∀ v, U v)
    (roundTrip : ∀ p v, g.parent p v →
      decode p (encode p (observational step noise p)) = observational step noise p)
    (v : V) : observational (recodeStep step encode decode) noise v =
      encode v (observational step noise v) := by
  induction v using (InvImage.wf g.rank Nat.lt_wfRel.wf).induction with
  | h v ih =>
    change runHard (localStepModel (recodeStep step encode decode)) noise (fun _ => none) v =
      encode v (runHard (localStepModel step) noise (fun _ => none) v)
    rw [runHard.eq_def, runHard.eq_def (localStepModel step)]
    change encode v (step v (noise v) (fun p hp => decode p
      (observational (recodeStep step encode decode) noise p))) =
      encode v (step v (noise v) (fun p _ => observational step noise p))
    have inputs : (fun p (hp : g.parent p v) => decode p
        (observational (recodeStep step encode decode) noise p)) =
        fun p (_ : g.parent p v) => observational step noise p := by
      funext p hp
      rw [ih p (g.parentBefore hp), roundTrip p v hp]
    rw [inputs]

/-- A cut subgraph's mechanisms remain Markov on the original graph. -/
def liftStep {cut : Graph V} (sub : ∀ p v, cut.parent p v → g.parent p v)
    (step : LocalStep cut Old U) : LocalStep g Old U :=
  fun v noise parents => step v noise (fun p hp => parents p (sub p v hp))

theorem lift_observational {cut : Graph V} (sub : ∀ p v, cut.parent p v → g.parent p v)
    (step : LocalStep cut Old U) (noise : ∀ v, U v) (v : V) :
    observational (liftStep (g := g) sub step) noise v = observational step noise v := by
  induction v using (InvImage.wf g.rank Nat.lt_wfRel.wf).induction with
  | h v ih =>
    change runHard (localStepModel (liftStep (g := g) sub step)) noise (fun _ => none) v =
      runHard (localStepModel step) noise (fun _ => none) v
    rw [runHard.eq_def, runHard.eq_def (localStepModel step)]
    change step v (noise v) (fun p (_ : cut.parent p v) =>
      observational (liftStep (g := g) sub step) noise p) =
      step v (noise v) (fun p _ => observational step noise p)
    have inputs : (fun p (_ : cut.parent p v) =>
        observational (liftStep (g := g) sub step) noise p) =
        fun p (_ : cut.parent p v) => observational step noise p := by
      funext p hp
      exact ih p (g.parentBefore (sub p v hp))
    rw [inputs]

end NPAdjustment.JointPropensity.Codec

#print axioms NPAdjustment.JointPropensity.Codec.recode_observational
#print axioms NPAdjustment.JointPropensity.Codec.lift_observational
