# Shpitser and Pearl (2009), effects of treatment on the treated

<!-- topic: Counterfactual identification -->

[Paper index](../paper-checks.md)

The effect on the treated (ETT) concerns the outcome under assignment
(x) among units with factual treatment (x'). Figure 1(a) gives a
front-door expression for this query. Theorem 2 treats general
semi-Markovian graphs and §4 gives a separate argument for binary
treatment. [UAI 2009 paper](https://proceedings.mlr.press/r7/shpitser09a.html)

## Front-door expression and binary treatment

[FrontDoorETT.lean](../../OpenCausalScience/Papers/ShpitserPearl2009/FrontDoorETT.lean)
checks the expression for the graph in Figure 1(a) under a finite
factorization. The latent distribution among units with factual
treatment (x') is used for both the counterfactual response and the
observational conditional response. `frontdoor_ett` then gives
(sum_z P(zmid x)P(ymid z,x')) on the stated support.

`binary_ett_from_intervention` checks the algebra of the off-diagonal
binary-treatment reduction. It assumes the interventional outcome
probability decomposes into the observed joint cell and the
counterfactual joint cell with the other factual treatment. The proof
subtracts the observed cell and divides by the supported probability of
the other factual treatment. The SCM consistency step that supplies this
partition, the general reduction in Theorem 2, and its failure cases
remain open here.
