# Causal graph foundations

The topics below follow their mathematical dependencies.

## Statistical graphical models

- **Conditional independence and support.** [Dawid](papers/dawid-1979-conditional-independence.md) supplies the finite event-cell laws used in the probability companions. The support condition for intersection and the limits of composition have separate exact witnesses.
- **Undirected models.** [Besag](papers/besag-1974-spatial-interaction.md), [Grimmett](papers/grimmett-1973-random-fields.md), and [Darroch, Lauritzen and Speed](papers/darroch-lauritzen-speed-1980-log-linear-markov-fields.md) connect the pairwise Markov property and clique factorization. [Moussouris](papers/moussouris-1974-gibbs-markov-constraints.md) gives the four-cycle support obstruction.
- **Directed models.** [Kiiveri, Speed and Carlin](papers/kiiveri-speed-carlin-1984-recursive-causal-models.md) contrast conditioning on a collider with the independence read from the undirected skeleton. [Lauritzen, Dawid, Larsen and Leimer](papers/lauritzen-et-al-1990-directed-markov-fields.md) connect local CI, a recursive mass product, and ancestral moral separation.
- **Clique computations.** [Lauritzen, Speed and Vijayan](papers/lauritzen-speed-vijayan-1984-decomposable-graphs.md) connect clique decomposition with triangulation. Given a perfect elimination order, Lean constructs bags with running intersection. [Lauritzen and Spiegelhalter](papers/lauritzen-spiegelhalter-1988-local-computations.md) supply the probability computation scope, with verified upward messages and compatible finite clique marginals.
- **Directed and undirected chain graphs.** [Lauritzen and Wermuth](papers/lauritzen-wermuth-1989-graphical-models.md) and [Frydenberg](papers/frydenberg-1990-chain-graph-markov.md) develop the LWF reading. [Andersson, Madigan and Perlman](papers/andersson-et-al-2001-amp-chain-graphs.md) give the AMP alternative. The three-vertex flag and [Drton's four-vertex example](papers/drton-2009-discrete-chain-graph-models.md) check how the readings differ. The [AMP separation companion](papers/levitz-et-al-2001-amp-p-separation.md) tracks the published table correction. [Lauritzen and Richardson](papers/lauritzen-richardson-2002-causal-chain-graphs.md) give the feedback interpretation and intervention questions.
- **ADMGs and marked mixed graphs.** [Richardson's ordered-local property](papers/richardson-2003-ordered-local-markov.md) and [head–tail partitions](papers/richardson-2009-admg-factorization.md) connect ADMG separation and finite probability calculations. The [mixed-graph Markov companion](papers/sadeghi-lauritzen-2014-mixed-graph-markov.md) proves the compositional graphoid rules on OCS's marked graph type. The [connecting-walk companion](papers/lauritzen-sadeghi-2018-unifying-markov.md) compares two separation definitions on the same graph domain. [Evans's mDAG companion](papers/evans-2016-margins-of-bayesian-networks.md) proves the graph properties of latent projection in Proposition 4.9 and Theorem 4.10 and checks two mDAGs that share an ADMG but differ in a three-way face. The [maximal arid projection companion](papers/shpitser-evans-richardson-2018-maximal-arid.md) proves Theorem 19 and the graph part of Proposition 21 through reachable closures.

## DAG separation and causal identification

1. **d-Separation.** The finite DAG reference checker searches for active simple paths and rejects coincident or conditioned endpoints. On the four-vertex examples, conditioning on the collider or its descendant connects the two parents. The chain and fork agree on all 48 queries with distinct singleton endpoints. The collider has the same skeleton and gives a different answer on one unconditioned query. [Reference checker](../OpenCausalScience/Graph/DSeparation.lean) · [Lean examples](../OpenCausalScience/Examples/DSeparation.lean) · [Geiger, Verma, and Pearl, Networks, 1990](https://doi.org/10.1002/net.3230200504)

   The [Bayes-ball companion](papers/shachter-1998-bayes-ball.md) proves that the directional worklist search agrees with the active-path criterion under its endpoint conventions.
2. **Do-calculus.** The [Pearl companion](papers/pearl-1995-do-calculus.md) derives Rule 1 for normalized finite kernels and Rule 2 from a factorized cut-regime table on supported cells. [Pearl, Biometrika, 1995](https://doi.org/10.1093/biomet/82.4.669)
3. **Tian's Identify procedure.** Ancestral marginalization and c-component extraction compute one causal factor from another. The [Q-decomposition companion](papers/tian-pearl-2003-q-decomposition.md) proves these steps for finite independent-root SCMs and uses them to justify successful execution of the graph plan under observational positivity. The 2003 report leaves identifiability unresolved when the ancestral reduction stalls. [Tian, 2002 dissertation](https://ftp.cs.ucla.edu/pub/stat_ser/r309.pdf) · [Tian and Pearl, 2003, Figure 7 and following discussion](https://ftp.cs.ucla.edu/pub/stat_ser/R290-L.pdf#page=26)

   The [dynamic-plan companion](papers/tian-2008-dynamic-plans.md) reduces policy identification to an atomic kernel using ancestors in the policy graph.
4. **Observational ID.** The [joint ID companion](papers/shpitser-pearl-2006-joint-id.md) proves that intervening on additional nonancestors leaves the query unchanged. The [graphical fixing companion](papers/richardson-et-al-2023-nested-markov.md) proves the persistence of fixable choices. A [later note by Shpitser](papers/shpitser-2023-id-failure.md) characterizes failure using the exact input query. [Huang and Valtorta, AAAI, 2006](https://cdn.aaai.org/AAAI/2006/AAAI06-180.pdf) · [Huang and Valtorta, UAI, 2006](https://www.cse.sc.edu/~mgv/papers/HuangValtortaUAI06.pdf)
5. **Conditional and partial-graph identification.** On finite ADMGs with a topological rank, the [Tian companion](papers/tian-2004-conditional-effects.md#failure-agreement-with-idc) proves that Tian's failure decision agrees with joint ID on the exact reduced query after any exhausted sequence of IDC Rule 2 exchanges. The [IDC companion](papers/shpitser-pearl-2006-conditional-idc.md) checks an exchange and normalization step and the example in the 2007 Appendum. The [MPDAG companion](papers/perkovic-2020-partial-causal-order.md) verifies bucket order. The [2019 PAG companion](papers/jaber-zhang-bareinboim-2019-idp.md) checks the recursive decomposition. The [2022 PAG companion](papers/jaber-et-al-2022-marginal-idp.md) checks the marginal bucket quotient, CIDP's single-vertex exchanges under explicit premises, and the exact reduced-joint hedge in Figure 4(c).
6. **Covariate sets.** The [confounding-equivalence companion](papers/pearl-paz-2014-confounding-equivalence.md) proves Theorem 1, Corollary 1 and Theorem 4 of Pearl and Paz for finite distributions with overlap, and the sufficiency of condition 1 of Theorem 2 under the Markov property. It checks the claims about Figures 1 and 2.
7. **Transportability.** The [Pearl–Bareinboim companion](papers/pearl-bareinboim-2014-external-validity.md) uses Rule 1 and observed target covariate weights to transport effects with source support. The [statistical transportability companion](papers/correa-bareinboim-2019-statistical-transportability.md) proves c\*-factor invariance (Lemma 3) under explicit kernel hypotheses, derives Equation (25) of Example 3 in exact models, and gives a chain on which Lemma 4 fails as printed.

## Selection recovery

1. **Population probabilities.** The [2014 companion](papers/bareinboim-tian-pearl-2014-selection-recovery.md) checks recovery of conditional cells and the search for a separating subset of available population covariates.
2. **Causal effects from selected data.** The [RC companion](papers/bareinboim-tian-2015-selection-recovery.md) checks recursive kernel extraction and division, with both recovery and failure cases. The [2019 companion](papers/correa-tian-bareinboim-2019-selection-identification.md#where-the-selected-only-rc-procedure-stops) checks the public six-vertex example in which RC stops and selected-only adjustment recovers the target.
3. **Causal effects with external data.** The [generalized adjustment companion](papers/correa-tian-bareinboim-2018-selection-adjustment.md) verifies the criterion for a pair of adjustment sets and its two-source formula. The [IDSB companion](papers/correa-tian-bareinboim-2019-selection-identification.md) checks population extension, mixed-source district factors, and the ratio in Figure 2(b).
4. **Odds ratios.** The [Chen–Pearl companion](papers/chen-pearl-2013-selection-bias-odds-ratio.md) proves that Equation 1, the recursive collapsibility test of Bareinboim and Pearl (2012), recovers the odds ratio under the Markov property when every variable is binary. It checks the resilient-path and drainage-graph criterion on every figure and gives two distributions on Figure 5 that agree after selection and differ in the odds ratio.

### Context-specific independence

The [CPT-tree companion](papers/boutilier-et-al-1996-context-specific-independence.md)
proves that context restriction preserves the local probability row and
that a parent skipped by every compatible path can be omitted. The
[context-specific tree companion](papers/duarte-solus-2026-context-specific-trees.md)
derives stage conditionals by marginalizing the tail of a finite tree.

The [Tikka–Hyttinen–Karvanen companion](papers/tikka-et-al-2019-context-specific-identification.md)
and the [root-control companion](papers/mokhtarian-et-al-2022-control-variable-csi.md)
share finite kernel operations for the context-specific effect and its
mixture. The root-control example also shows how a shared outcome
mechanism lets one context identify the overall effect.
[State-specific identification](papers/chen-darwiche-2026-state-specific-identifiability.md)
distinguishes recovery of one treatment entry from recovery of the whole
interventional table. The
[missingness-pattern companion](papers/de-aguas-et-al-2025-missingness-specific-recovery.md)
combines pattern-specific identification formulas using their population weights.

## Counterfactual identification and path-specific effects

1. **Parallel worlds.** The [ID* and IDC* companion](papers/shpitser-pearl-2008-counterfactual-id.md) proves that merging equivalent world copies preserves event mass and checks the published exchange, district, and normalization trace.
2. **Nested queries and available sources.** The [CTFID companion](papers/correa-lee-bareinboim-2021-counterfactual-identification.md) proves the finite unnesting identity, checks which experiments supply a district kernel, and proves a conditional cancellation on Figure 6(a).
3. **Selected paths.** The [recanting witness companion](papers/avin-shpitser-pearl-2005-path-specific-effects.md) gives an exact two-model witness. The [recanting district companion](papers/shpitser-2013-longitudinal-mediation.md) verifies the finite ADMG criterion. The [edge g-formula](papers/shpitser-tchetgen-tchetgen-2016-intervention-hierarchy.md) and the [PS-IDC companion](papers/malinsky-shpitser-richardson-2019-conditional-path-effects.md) check edge interventions and the examples that distinguish marginal from conditional path-specific identification.

## DAG equivalence and discovery

1. **Markov equivalence and essential graphs.** The [Verma–Pearl companion](papers/verma-pearl-1990-dag-equivalence.md) characterizes equivalence by skeletons and unshielded colliders. The [covered reversal companion](papers/chickering-1995-covered-reversals.md) proves d-separation preservation and constructs a sequence of reversals toward an equivalent DAG. The [essential-graph companion](papers/andersson-madigan-perlman-1997-essential-graphs.md) proves that the compelled arrows order chordal components. The [PDAG extension companion](papers/wienobst-bannach-liskiewicz-2021-pdag-extension.md) characterizes consistent extensions by potential-sink elimination.
2. **PC.** The [oracle PC companion](papers/spirtes-glymour-1991-pc.md) proves exact skeleton recovery and unshielded-collider detection under agreement between the oracle and d-separation. The [orientation companion](papers/meek-1995-orientation.md) proves that R1–R4 preserve consistent extensions when the input orients the original unshielded colliders. It proves maximal orientation on complete skeletons. Meek's Theorem 3 gives maximal orientation for DAG patterns under R1–R3. Theorem 4 adds R4 and consistent background knowledge. [Meek, UAI, 1995](https://arxiv.org/abs/1302.4972)

   The [order-independent PC companion](papers/colombo-maathuis-2014-order-independent-pc.md) proves order independence of the PC-stable skeleton and CPC decisions for a fixed conditional-independence table and complete candidate enumeration. MPC's vote also requires a duplicate-free enumeration. Stored separating sets can vary with order. The [conservative PC companion](papers/ramsey-zhang-spirtes-2006-conservative-pc.md) proves that the CPC e-pattern represents the true DAG under the Markov condition and adjacency-faithfulness, and checks a four-state chain on which PC orients a false collider.
3. **Greedy equivalence search (GES).** The [Insert and Delete companion](papers/chickering-2002-greedy-equivalence-search.md) proves the validity tests in both directions on the essential graph of any finite DAG. The two-phase large-sample result additionally needs the score and distribution assumptions that make the search consistent. [Chickering, JMLR, 2002](https://jmlr.org/papers/v3/chickering02b.html)

   The [ARGES companion](papers/nandy-hauser-maathuis-2018-arges.md) proves Theorem 4.1 of Nandy, Hauser and Maathuis, which characterizes when one DAG fails to be an independence map of another. Their consistency results for GES and ARGES are not formalized.

4. **Permutation-based discovery.** A shared [ordered Markov result](../OpenCausalScience/Discovery/OrderedMarkov.lean) derives the global Markov property of the order DAG from a graphoid and the singleton CI oracle. The [sparsest permutation companion](papers/raskutti-uhler-2018-sparsest-permutations.md) proves exhaustive oracle recovery under the sparsest Markov representation condition. The [GRaSP companion](papers/lam-et-al-2022-grasp.md) connects the inclusion transformation to covered tuck paths and MEC recovery. The [BOSS companion](papers/andrews-et-al-2023-boss.md) proves the population projection guarantee and connects it to backward equivalence search. Both greedy recovery proofs use the checked [Chickering transformation](papers/chickering-2002-greedy-equivalence-search.md#the-inclusion-transformation).

The [SNAP companion](papers/schubert-claassen-magliacane-2025-snap.md) shows
when an induced subgraph preserves the adjacencies and orientations of
a CPDAG.

## Latent variables, selection, and FCI

1. **Ancestral graphs and MAG equivalence.** Extend path separation to m-separation. Start by checking one inducing-path or marginalization example, then introduce maximal ancestral graphs (MAGs) and the characterization by adjacencies and colliders with order. Ancestral graphs representing selection can include undirected edges. State the allowed edge types for each example. [Richardson and Spirtes, 2002](https://www.cmu.edu/dietrich/philosophy/docs/spirtes/annals2002.pdf) · [Ali, Richardson, and Spirtes, 2009, Theorem 3.7](https://www.cmu.edu/dietrich/philosophy/docs/spirtes/AOS626.pdf)
2. **PAGs and Fast Causal Inference (FCI).** Define a partial ancestral graph by the invariant endpoint marks of a MAG equivalence class. Start with orienting an unshielded collider from an oracle separating set, then study a discriminating-path example. Zhang's completeness result concerns invariant marks under the stated causal assumptions, allowing latent confounding and selection bias. Ancestral-graph do-calculus is a later identification topic. [Spirtes, Meek, and Richardson, UAI, 1995](https://www.microsoft.com/en-us/research/publication/causal-inference-in-the-presence-of-latent-variables-and-selection-bias/) · [Jiji Zhang, Artificial Intelligence, 2008](https://doi.org/10.1016/j.artint.2008.08.001) · [Jiji Zhang, JMLR, 2008](https://www.jmlr.org/papers/v9/zhang08a.html)

   The [minimal-independence companion](papers/claassen-heskes-2011-logical-causal-discovery.md) proves Lemma 2 of Claassen and Heskes, which reads causal and non-causal relations off minimal (in)dependencies in DAGs with selection nodes. For minimal separating sets it gives the separator ancestry that the [FCI+ closure](papers/claassen-et-al-2013-fci-plus.md) takes as a premise. The completeness of their LoCI algorithm rests on the completeness of augmented FCI, which is not formalized.

The [FCI+ companion](papers/claassen-et-al-2013-fci-plus.md) proves the
closure construction for recorded separating sets and checks a graph
where a separator must reach outside both endpoint neighborhoods.

The [GPS companion](papers/claassen-bucur-2022-greedy-pag-search.md)
checks the ordered-triple recurrence and its published MAG example.

### Feedback and contexts

The [cyclic FCI companion](papers/mooij-claassen-2020-cyclic-fci.md)
checks the σ-separation walk search and the published acyclification example.
Its [acyclic equality theorem](papers/mooij-claassen-2020-cyclic-fci.md#the-acyclic-equality)
gives the conditions for agreement with ordinary separation.

The [cyclic directed-graph equivalence companion](papers/claassen-mooij-2023-cyclic-equivalence.md) uses ordinary d-separation and checks CMAG edge insertions, the search for u-structure entries and facts from Figures 1–3 of the corrected edition. The general characterization and CPAG construction are separate proof obligations.

The [Joint Causal Inference companion](papers/mooij-magliacane-claassen-2020-joint-causal-inference.md)
uses the σ-separation walk criterion for the three-variable LCD graph classification
and proves the corresponding intervention formula under a finite
factorization premise. Its [direct intervention targets](papers/mooij-magliacane-claassen-2020-joint-causal-inference.md#direct-intervention-targets) section checks the Proposition 42 readouts under their graphical premises. The [domain-pivot companion](papers/boeken-et-al-2024-domain-pivot.md)
checks transport between intervention domains when the conditional mean
is invariant within a supported pivot cell.

The [cyclic causal calculus companion](papers/forre-mooij-2020-cyclic-causal-calculus.md)
checks the selected-population adjustment example and computes
consolidated districts as reachability through bidirected edges and
strongly connected components.

## Experiment design and interventional equivalence

The arrows show how the research question changes or which graph result the
next formalization reuses.

```mermaid
flowchart LR
  ID["Shpitser–Pearl 2006 / ID hedges"] -->|Choose a regime that hits the hedges| AK["Akbari et al. 2022, extended 2025"]
  AK -->|Design an experiment that permits adjustment| EL["Elahi et al. 2024"]
  MEC["Verma–Pearl 1990 / DAG equivalence"] -->|Compare perfect-intervention cut graphs| HB["Hauser–Bühlmann 2012"]
  HB -->|Distinguish every DAG of a given skeleton| KD["Kocaoglu et al. 2017"]
  HB -->|Optimize directions resolved by singleton experiments| GH["Ghassami et al. 2018"]
  HB -->|Bound the added targets by the largest clique of lines| HB14["Hauser–Bühlmann 2014"]
  HY13["Hyttinen et al. 2013"] -->|Reuse the count of separating systems| HB14
  MEC -->|Enumerate possible parents within one observational class| IDA["Maathuis et al. 2009 / IDA"]
  IDA -->|Require the parent choices to share a DAG| JIDA["Nandy et al. 2017 / joint-IDA"]
```

The effect-specific line starts with a known graph and a target query.
The [minimum-cost district companion](papers/akbari-et-al-2025-optimal-experiment-design.md)
checks how a single experiment resolves the hedges and which targets are
optimal in the worked example. The [proxy experiment companion](papers/elahi-et-al-2024-fast-proxy-experiment-design.md)
checks the graph cut for adjustment and verifies the outcome-intervention
counterexample. The protected cut keeps the target mechanisms available.
The companion also proves the external-intervention identity for ranked
binary SCMs.

The structure-learning line starts with candidates for the unknown graph.
The [cut-graph companion](papers/hauser-buhlmann-2012-interventional-equivalence.md)
gives the graph-level equivalence criterion. The
[active-learning companion](papers/hauser-buhlmann-2014-active-learning.md)
proves that $k$ added targets can identify an interventional class exactly
when $\lceil \log_2 \omega \rceil \le k$, given an $\omega$-coloring of its
lines and an $\omega$-vertex clique. For each ordered pair in the clique,
the lower bound requires a representative DAG with that direction as a
covered arrow. Lean checks the hypotheses for the complete graph and Figure 4. The
[experiment-selection companion](papers/hyttinen-eberhardt-hoyer-2013-experiment-selection.md)
proves the least numbers of experiments in Eqs. (1) and (2) of Hyttinen,
Eberhardt and Hoyer, the second through Sperner's theorem in the Mathlib
analysis package. The
[minimum-cost skeleton companion](papers/kocaoglu-et-al-2017-cost-optimal-graph-learning.md)
checks when a design distinguishes every orientation and derives its cost
from vertex covers. The [budgeted orientation companion](papers/ghassami-et-al-2018-budgeted-experiment-design.md)
proves monotonicity for singleton experiments and derives diminishing
returns from the singleton union identity. Lean checks the identity and
diminishing returns on a three-vertex path. The reverse inclusion of the
union identity on general graphs and agreement with the paper's Meek
closure remain open.

The [IDA](papers/maathuis-kalisch-buhlmann-2009-ida.md) and
[joint-IDA](papers/nandy-maathuis-richardson-2017-joint-ida.md) companions
use one observational CPDAG. They show how compatible parent sets describe
the available effect calculations as the representative DAG varies.

### Interventions with latent variables

The [latent experimental-design companion](papers/kocaoglu-et-al-2017-latent-experimental-design.md)
checks how a separating set of randomized experiments recovers ancestry
among observed vertices. The [controlled soft-intervention companion](papers/kocaoglu-et-al-2019-controlled-soft-interventions.md)
uses comparison roots constructed from known target differences. The
[unknown-target companion](papers/jaber-et-al-2020-unknown-soft-targets.md)
records differences between mechanisms for each pair of regimes. Both
use ancestral marginalization to obtain augmented MAGs. Lean checks the
root construction and the published separation examples. CGA compares
the augmented MAGs, including examples with different proposed targets.

## Missing data and selection recovery

The [Mohan–Pearl–Tian companion](papers/mohan-et-al-2013-missing-data.md)
uses observed response rates to recover the target joint, including in
the cross-censoring example. The [2014 testability companion](papers/mohan-pearl-2014-missing-data-testability.md)
checks observable restrictions of the model. The
[2018 example](papers/mohan-pearl-2018-consistent-estimation-missing-data.md)
and [2021 survey companion](papers/mohan-pearl-2021-missing-data-factorization.md)
recover supported conditional and joint cells from observed proxies.

The [MAR companion](papers/tian-2015-missing-at-random.md) proves that
G-MAR gives MAR+ for compatible distributions and that MAR+ gives MAR\*.
The converse directions are proved under the paper's added hypotheses: a
possible all-missing pattern, positivity, or faithfulness.
Rubin's MAR itself cannot be read off the m-graph. The
[m-adjustment companion](papers/saadati-tian-2019-m-adjustment.md) checks
the criterion on the published m-graphs and gives two m-graphs on which
Algorithm 1 outputs nothing although the empty set satisfies the criterion.

[Complete-case selection](papers/mohan-pearl-2018-consistent-estimation-missing-data.md#what-complete-case-selection-retains)
connects these results to [selection recovery](#selection-recovery).
The complete-case conditional and the population stratum margin together
give the population joint. A missing-data record can retain the stratum
in an incomplete row. With selected-only data the population margin must
come from other information. Two positive binary models illustrate this
difference: their complete cases agree and their population joints differ.

The [Nabi–Bhattacharya–Shpitser companion](papers/nabi-et-al-2020-missing-data-full-law.md)
checks self-censoring in a binary model and characterizes the graph structure
of colluding paths. Its full-law query includes the response mechanism.
The general probability-level odds-ratio recovery remains a proof target.

## Single-world graphs

The [single-world intervention graph companion](papers/richardson-robins-2013-swig.md)
checks node splitting, path maps and fixed-label rules. The probability
factorization remains a proof target.

## Linear graphical models

The [trek separation companion](papers/sullivant-et-al-2010-trek-separation.md)
proves the graph reduction to two-copy reachability. The
[one-factor tetrad companion](papers/silva-et-al-2006-linear-latent-structure.md)
derives the covariance equality for four distinct indicators with
uncorrelated measurement errors. The
[global identifiability companion](papers/drton-foygel-sullivant-2011-global-identifiability.md)
proves the graphical side of Theorem 2 of Drton, Foygel and Sullivant: an
acyclic mixed graph has an induced subgraph with a converging arborescence
and a connected bidirected part exactly when it is not arid. The
[half-trek paper companion](papers/foygel-et-al-2012-half-trek-criterion.md)
checks two instrumental-variable coefficient ratios and states the graph
conditions of Theorems 1 and 2. It proves the flow test of Theorem 8 for
integral flows and classifies the graphs of Figure 4. The
[conditional-instrument companion](papers/van-der-zander-textor-liskiewicz-2015-conditional-instruments.md)
proves that a conditional instrument exists exactly when an ancestral one
exists, and that the nearest-separator search decides whether a given
variable is an ancestral instrument. The algebraic
conclusions of the half-trek theorems, the general covariance rank theorem
and the clustering guarantee remain proof targets.
