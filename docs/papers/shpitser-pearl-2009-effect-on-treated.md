# Shpitser and Pearl (2009), effects of treatment on the treated

<!-- topic: Counterfactual identification -->

[Paper index](../paper-checks.md)

The effect on the treated (ETT) concerns the outcome under assignment
$x$ among units with factual treatment $x'$. Figure 1(a) gives a
front-door expression for this query. Theorem 2 treats general
semi-Markovian graphs and §4 gives a separate argument for binary
treatment. [UAI 2009 paper](https://proceedings.mlr.press/r7/shpitser09a.html)

## Front-door expression and binary treatment

[FrontDoorETT.lean](../../OpenCausalScience/Papers/ShpitserPearl2009/FrontDoorETT.lean)
checks the expression for the graph in Figure 1(a) under a finite
factorization. The latent distribution among units with factual
treatment $x'$ is used for both the counterfactual response and the
observational conditional response. `frontdoor_ett` then gives
$\sum_z P(z\mid x)P(y\mid z,x')$ on the stated support.

`binary_ett_from_intervention` checks the algebra of the off-diagonal
binary-treatment reduction. It assumes the interventional outcome
probability decomposes into the observed joint cell and the
counterfactual joint cell with the other factual treatment. The proof
subtracts the observed cell and divides by the supported probability of
the other factual treatment.

[TreatmentCopy.lean](../../OpenCausalScience/Papers/ShpitserPearl2009/TreatmentCopy.lean)
proves consistency and supplies this partition for arbitrary finite
binary SCMs. `binary_ett_of_scm` proves the off-diagonal formula with
the observational joint cell and the probability of the other factual
treatment, whenever that conditional is supported.

## Treatment-copy reduction for a finite SCM

[TreatmentCopy.lean](../../OpenCausalScience/Papers/ShpitserPearl2009/TreatmentCopy.lean)
cuts the original treatment's outgoing edges, supplies the assigned
value through the affected mechanisms, and keeps the factual
treatment's own equation. `copy_conditional_eq_ett` proves that the
conditional in this regime equals the ETT for every Boolean event
outside the treatment, on supported factual treatment cells. The
same unit noise is used on both sides and may be shared among equations.
Recovering the conditional from the original observational law, and
characterizing nonidentification, still require the graphical part of
Theorem 2.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2009, PMLR R7 | Source comparison of Figure 1(a), Theorem 2 and the binary reduction | `gpt-6.3-astra` | `persistent` | The front-door expression conditions on the factual treatment in the outcome term. Binary subtraction requires support for the other treatment. |
