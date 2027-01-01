# Causal Graph Algorithms and Lean

These records connect [CGA's Python and C implementations](https://github.com/snu-causality-lab/cga) to published algorithms and Lean results. The [paper checks](paper-checks.md) give the source editions, theorem premises and declarations. The replay instructions identify the implementation and finite comparison for each run.

The [notation guides](notation/README.md) explain how paper symbols map to CGA keywords and Lean statements in adjustment, identification, and PAG/MAG equivalence.

| CGA operation | Published statement or example | What Lean checks |
| --- | --- | --- |
| `d_separated`, `d_separated_sets` | Ancestral moralization and the active-path criterion. | On finite DAGs, deleting the conditioning set from the ancestral moral graph separates the query sets exactly when no active simple path joins them. The query sets are disjoint from the conditioning set. Lean also proves the Boolean ancestral-moral traversal implements this criterion. CGA uses the same reduction with undirected reachability. [Theorem 35](papers/perkovic-et-al-2018-dag-adjustment.md#ancestral-moralization) · [Bayes-ball worklist](papers/shachter-1998-bayes-ball.md) |
| `m_separated`, `m_separated_sets` | The active edge-path criterion for ancestral graphs and ADMGs. | On finite mixed graphs with the stated endpoint restriction, the incoming-arrowhead search returns separation exactly when no vertex-simple active path joins the query sets. Distinct directed and bidirected edges stay distinct on a bow. [Worklist theorem and scope](papers/richardson-spirtes-2002-ancestral-graphs.md#arrival-state-search) |
| `find_m_separator`, `find_minimal_m_separator`, `m_separator_is_minimal` | Van der Zander, Liśkiewicz and Textor (2019), the 2023 corrigendum, and van der Zander and Liśkiewicz (2020). | Lean checks both executable finders and the minimality test for finite fully specified mixed graphs. The ADMG minimal finder proves correctness through CGA's latent-root expansion. [Corrected loop analysis](papers/van-der-zander-et-al-2019-ancestral-graphs.md) · [DAG and mixed-graph FindMinSep](papers/van-der-zander-liskiewicz-2020-minimal-separators.md) |
| `adjustment_set_is_valid`, `find_adjustment_set`, `find_minimal_adjustment_set` | Perković et al. (2018), Definitions 3 and 6. | On finite DAGs, first-arrow reachability computes the forbidden set and deletes exactly the proper back-door edges. For fully oriented graphs under the companion's amenability and forbidden-set assumptions, active proper noncausal paths exist exactly when the proper back-door graph has an active connection. [DAG construction](papers/perkovic-et-al-2018-dag-adjustment.md#dag-back-door-construction) · [Mixed-graph blocking](papers/perkovic-et-al-2018-dag-adjustment.md#blocking-and-separation-on-fully-oriented-graphs) · [Figure 2B](papers/witte-et-al-2020-efficient-adjustment.md#figure-2b) · [Figure 2F](papers/witte-et-al-2020-efficient-adjustment.md#figure-2f) |
| `find_frontdoor_adjustment_set`, `frontdoor_adjustment_set_is_valid` | Wienöbst, van der Zander and Liśkiewicz (2024), Algorithms 1–2 and Theorem 2. | Two-state rule closure and finite DAG reference search. [Proof and Figure 2](papers/wienobst-et-al-2024-frontdoor-adjustment.md) · [Replay](#compare-constrained-front-door-search) |
| `dag_markov_equivalent` | Verma–Pearl (1990), Lemmas 1–2 and Theorem 1. | The finite Lean signature test returns true exactly when every graphical d-separation query agrees. A mismatch yields a distinguishing query. [DAG equivalence](papers/verma-pearl-1990-dag-equivalence.md) |
| `CPDAG.from_dag`, `find_consistent_dag_extension` | Andersson–Madigan–Perlman Proposition 4.1 and the potential-sink criterion from Dor–Tarsi and Wienöbst et al. | The semantic essential graph has ordered chordal components, and a consistent DAG extension exists exactly when a potential-sink elimination order exists. Removing any potential sink preserves extendability. [Essential graphs](papers/andersson-madigan-perlman-1997-essential-graphs.md) · [PDAG extension](papers/wienobst-bannach-liskiewicz-2021-pdag-extension.md) |
| `mag_markov_equivalent` | Ali–Richardson–Spirtes (2009), Proposition 3.6 and Figures 4 and 6. | Equivalent maximal graphs agree on adjacencies and unshielded colliders. The finite figure checks include two graphs with the same order-zero signature and different m-separations, and equivalent graphs in which the displayed vertex sequence has different discriminating-path status. [MAG equivalence](papers/ali-richardson-spirtes-2009-mag-equivalence.md) |
| `dag_optimal_adjustment_set`, `dag_forbidden_projection` | Henckel et al. O-set construction and Witte et al. Proposition 10. | In a finite DAG with disjoint treatment and outcome sets and the stated descendant premise, the O-set equals the outcome's parent set in the forbidden projection, excluding treatments and outcomes. [Henckel](papers/henckel-et-al-2022-dag-o-set.md) · [Witte](papers/witte-et-al-2020-efficient-adjustment.md#the-o-set-in-the-forbidden-projection) |
| `runge_o_set` | Runge's revised O-set Definitions 3–4. | The finite ADMG construction uses the stated eligibility test, and reduces to the parent part with no bidirected edges. [Runge](papers/runge-2021-o-set.md) |
| `smucler_adjustment_set` | Smucler–Sapienza–Rotnitzky's efficiency graph. | Projecting away ignored vertices preserves separation with the required policy covariates conditioned on. Cuts correspond to eligible ancestral graphical adjustment sets with the stated restrictions. [Efficiency graph](papers/smucler-et-al-2022-adjustment-efficiency-graph.md) |
| `meek_closure` | Meek's orientations. | R1–R4 preserve the set of consistent extensions when the input already orients the original unshielded colliders. The closure is maximal on complete skeletons. [Meek](papers/meek-1995-orientation.md) |
| `find_directed_edge_visibility_witness` | Zhang's visibility criterion. | The visibility witness excludes an inducing walk into the source given the projection interface in the paper companion. [Zhang](papers/zhang-2008-causal-reasoning.md) |
| `identify_causal_effect` | Exact-query hedge reasoning for ID. | Lean verifies the finite pair of models in the Figure 1(c) record and proves that the graphical fixed-point obstruction persists through valid fixing orders. [Shpitser](papers/shpitser-2023-id-failure.md) |
| `identify_pag_causal_effect` | Marginal IDP. | Lean checks the Figure 3(a) graph cuts and proves the bucket quotient under explicit mechanism and support assumptions. Deriving these assumptions from the graph criterion and the full algorithm proof remain open. [Jaber](papers/jaber-et-al-2022-marginal-idp.md) |
| `identify_conditional_causal_effect`, `find_fixing_sequence` | IDC and graphical fixing. | The conditional identification proof composes one supported Rule 2 exchange with normalization of the reduced joint. On finite ADMGs, Tian's failure test agrees with the joint ID decision after exhausting exchanges. The graphical fixing proof preserves other fixable choices and shows final graph equality. Positive kernel order invariance follows from divisor laws at valid fixing prefixes. [IDC](papers/shpitser-pearl-2006-conditional-idc.md) · [Failure agreement](papers/tian-2004-conditional-effects.md) · [Fixing](papers/richardson-et-al-2023-nested-markov.md) |
| `identify_mpdag_causal_effect` | Perković's partial causal ordering. | The bucket order and its projection to the query vertex set are correct given component labels, which are proved to exist. The paper example includes a directed edge within a bucket. [MPDAG partial causal order](papers/perkovic-2020-partial-causal-order.md) |
| `identify_counterfactual`, `identify_conditional_counterfactual` | Single-world reductions and source selection. | The Lean companions check shared-exogenous graph merging, the worked ID* and IDC* trace, finite unnesting, and source lookup for a supplied CTFIDU factor. CGA's value API handles its documented single-world routes and logical cases. [ID* and IDC*](papers/shpitser-pearl-2008-counterfactual-id.md) · [CTFIDU and CTFID](papers/correa-lee-bareinboim-2021-counterfactual-identification.md) · [CGA scope](https://github.com/snu-causality-lab/cga/blob/v0.2.0a1/docs/reference/PUBLISHED_IDENTIFICATION.md#counterfactuals) |
| `recover_conditional_distribution` | Conditional recovery from selected data. | The selected and population conditional cells coincide under the stated separation and support. Lean also checks the external-separator search and published positive and negative examples. [Bareinboim, Tian and Pearl 2014](papers/bareinboim-tian-pearl-2014-selection-recovery.md) |
| `recover_causal_effect` | Selected-only RC. | Lean verifies the recursive graph plan and its successful execution from the local kernel laws. The six-vertex public fixture gives an instance where RC stops and selected-only adjustment still recovers the effect. [RC](papers/bareinboim-tian-2015-selection-recovery.md) · [Counterexample](papers/correa-tian-bareinboim-2019-selection-identification.md#where-the-selected-only-rc-procedure-stops) |
| `selection_adjustment_pair_is_valid`, `find_selection_adjustment_pair`, `iter_selection_adjustment_pairs` | Generalized adjustment with selected data and an optional population margin. | The Boolean predicate implements Definition 9, including proper first arrows and source availability. Lean checks the two-source formula under explicit support and local probability identities. [Correa, Tian and Bareinboim 2018](papers/correa-tian-bareinboim-2018-selection-adjustment.md) |
| `recover_causal_effect_with_external_data` | IDSB and RCE with a same-population margin. | Lean checks population extension, the mixed-source district product under its local prefix identities, and the worked RCE graph trace. Figure 2(b)'s ratio recovers the response in a finite product-noise model. [Correa, Tian and Bareinboim 2019](papers/correa-tian-bareinboim-2019-selection-identification.md) |
| `hedge_hull`, `find_minimum_cost_intervention` | Akbari et al., single-district intervention design. | Lean proves the graph fixed point, hedge hitting equivalence and the paper example. CGA searches by recomputing the hull after a candidate intervention. [Akbari et al.](papers/akbari-et-al-2025-optimal-experiment-design.md) |
| `dag_intervention_markov_equivalent` | Hauser and Bühlmann, perfect-intervention cut graphs. | Lean proves equivalence of cut separation and cut signatures and the conservative-family criterion. Both projects reproduce the split in Figure 2. [Hauser and Bühlmann](papers/hauser-buhlmann-2012-interventional-equivalence.md) |
| `ida_parent_sets`, `joint_ida_parent_sets`, `joint_ida_parent_counts` | Maathuis et al.'s local IDA and Nandy et al.'s joint-IDA. | Lean verifies the local extension criterion and joint support by chain components. CGA also enumerates semi-local multiplicities. [IDA](papers/maathuis-kalisch-buhlmann-2009-ida.md) · [Joint-IDA](papers/nandy-maathuis-richardson-2017-joint-ida.md) |
| `find_minimum_cost_proxy_adjustment` | Elahi et al. Algorithm 1 and the protected intervention domain of §4. | Lean proves the split-network cut equivalence, counterexamples to the printed criterion, and the repaired Eq. (6) for ranked binary SCMs. CGA replays the paper example and the counterexample graph. [Elahi et al.](papers/elahi-et-al-2024-fast-proxy-experiment-design.md) |
| `mohan_joint_recovery_factors`, `mohan_binary_independence_interval` | Mohan–Pearl–Tian Eq. (6) and Mohan–Pearl binary testability. | Lean checks the supported joint recovery formula and interval characterization, with the published cross-censoring and binary tables. [Joint recovery](papers/mohan-et-al-2013-missing-data.md) · [Testability](papers/mohan-pearl-2014-missing-data-testability.md) |
| `find_colluding_path`, `missing_data_full_law_obstructions` | Nabi et al.'s ADMG full-law criterion. | Lean proves how a colluding path decomposes at its bidirected interior. CGA compares its search with marked simple paths. [Nabi et al.](papers/nabi-et-al-2020-missing-data-full-law.md#reading-a-colluding-path-from-a-mixed-graph) |
| `controlled_soft_intervention_markov_equivalent`, `psi_markov_equivalent` | Controlled and unknown-target soft interventional equivalence. | Lean checks comparison roots and finite separation profiles. CGA constructs and compares augmented MAGs using the source criteria. [Known targets](papers/kocaoglu-et-al-2019-controlled-soft-interventions.md) · [Unknown targets](papers/jaber-et-al-2020-unknown-soft-targets.md) |
| `iter_m_separators`, `find_minimum_cost_m_separator` | Van der Zander, Liśkiewicz and Textor, ListSep and MinCostSep. | Lean proves constrained interval enumeration, including minimal outputs, and proves the node-split cut-cost correspondence. The companion distinguishes the Python solver replay from implementation refinement, delay and resource bounds. [Separator search](papers/van-der-zander-et-al-2019-separator-search.md) |
| `list_mag_equivalence_class` | Wang–Du–Zhou branching on endpoint marks. | Lean proves sound, complete, duplicate-free leaf enumeration for a tree with exhaustive disjoint splits, sound closures and admissible fully marked leaves. Establishing its premises for the complete Python search is a separate obligation. [MAG listing](papers/wang-du-zhou-2025-mag-listing.md#branching-correctness) |
| C LEG traversal | Zhang–Spirtes local legitimate reversals and class-level LEG. | The reference parent tree has complete, duplicate-free traversal when each nonroot graph admits a legal root-decreasing reversal. Class connectivity, LEG construction and the C refinement are separate obligations. [LEG](papers/zhang-spirtes-2005-legitimate-mark-changes.md#class-legs-and-reverse-search) |
| PAG/FCI closure | Zhang's orientation rules and invariant marks. | The paper record distinguishes the supported individual-rule proofs and closure preserving matched MAGs from completeness of invariant marks. [FCI](papers/zhang-2008-fci-orientation-rules.md#sound-closure-and-invariant-marks) |
| `identify_generalized_causal_effect`, `identify_conditional_generalized_causal_effect` | gID/c-gID across a supplied collection of interventional distributions. | Lean checks selected graph operations and identifiable factor assembly. Positive finite model hypotheses and the limits of historical completeness arguments are recorded per source. [Lee–Correa–Bareinboim](papers/lee-correa-bareinboim-2019-gid.md) · [Kivva gID](papers/kivva-et-al-2022-general-identifiability.md) · [Kivva c-gID](papers/kivva-et-al-2023-conditional-general-identifiability.md) |
| `identify_mpdag_causal_effect`, `enumerate_mpdag_effects` | Partial causal ordering and IDGraphs. | The ordered bucket intersections are correct under the stated extension and closure premises. In the reference IDGraphs split tree, each DAG in the initial class belongs to exactly one leaf. Shortest-path and causal distinguishability obligations are tracked separately. [Bucket order](papers/perkovic-2020-partial-causal-order.md) · [IDGraphs](papers/guo-perkovic-2021-idgraphs.md#dag-class-partition) |
| `conditional_adjustment_set_is_valid`, `find_conditional_adjustment_set` | LaPlante–Perković conditional adjustment in an MPDAG or PAG. | Lean proves the finite probability identity under outcome exchange, covariate invariance, and evidence support. The class-specific graph criterion and construction are separate. [Conditional adjustment](papers/laplante-perkovic-2024-conditional-adjustment.md) |
| `find_lsas_adjustment` | Li et al. R1 and R2 sufficient rules. | Lean checks the restriction from the EHS rules and three finite CI examples, including the Appendix D.4 proof-step fixture. A negative local result leaves adjustment and identification undecided. [LSAS](papers/li-et-al-2025-lsas.md) |
| `tian_adjustment_to_uca` | Jung–Tian–Bareinboim's corrected grouping of Eq. (4). | Lean preserves every sampled/fixed treatment occurrence and the product for each cell. This compiler result concerns the Tian-to-UCA representation. [Tian-to-UCA](papers/jung-tian-bareinboim-2024-unified-adjustment.md#corrected-grouping) |
| `ancestral_multi_world_network`, `counterfactual_d_separated`, `consistency_rule_applies`, `exclusion_rule_applies` | Correa–Bareinboim Algorithm 1 and Rules 1–3. | Lean proves the unit-wise clamp rules, supported independence substitution, exogenous fork mapping and a fixed-binary-domain example. Full graphical independence soundness and algorithm refinement are tracked in the companion. [AMWN](papers/correa-bareinboim-2025-counterfactual-calculus.md) |
| [`find_recanting_district`](https://github.com/snu-causality-lab/cga/blob/v0.3.0a1/docs/reference/PUBLISHED_IDENTIFICATION.md#recanting-districts) | Shpitser, Definition 2 and Figures 4–5. | Lean checks the literal proper-path criterion and the figures. The Appendix A.3/A.6 comparison concerns the path-selection and edge-coloring conventions. [Recanting districts](papers/shpitser-2013-longitudinal-mediation.md#path-selection-and-edge-coloring) |
| `find_global_identifiability_obstruction` | Drton, Foygel and Sullivant (2011), Figures 1, 3 and 4. | In an acyclic mixed graph a nonsingleton reachable closure gives an induced set with a converging arborescence and a connected bidirected part. Figures 1, 3 and 4 check the obstruction. Remaining proof work covers the correspondence with injectivity of the covariance parametrization. [Drton–Foygel–Sullivant](papers/drton-foygel-sullivant-2011-global-identifiability.md) |
| `classify_half_trek` | Foygel, Draisma and Drton (2012), the half-trek criterion. | Allowed per-target flow walks correspond to half-trek systems. Completed orders certify the graph condition, and a stalled search rules it out. The separate integral flow test recognizes the graphical infinite-to-one condition. Remaining proof work covers residual solver correctness and the algebraic parameter conclusions. [Foygel–Draisma–Drton](papers/foygel-et-al-2012-half-trek-criterion.md) |
| `identify_context_specific_causal_effect` | Mokhtarian et al. (2022), root-control context-specific identification. | The finite root-control mixture identity and a positive-domain counterexample to necessity. CGA implements the sufficient rule with an explicit context-level failure. Remaining proof work covers general reduction from labelled graphs to context-specific latent projections. [Mokhtarian et al., AISTATS 2022](papers/mokhtarian-et-al-2022-control-variable-csi.md) |
| `find_budgeted_singleton_design` | Ahmaditeshnizi et al. (2020), LazyIter. | A finite reference computes the worst-case number of oriented edges by comparing DAGs with matching cut signatures. The triangle and the authors' seven-vertex example check separate experiments and budgeted scores. Remaining proof work covers general component decomposition and the dynamic-programming recurrence. [LazyIter](papers/ahmaditeshnizi-et-al-2020-lazyiter.md) |
| `learn_cyclic_reachability`, `learn_cyclic_graph` | Mokhtarian et al. (2023), Lemma 30 and Corollary 32. | Reachability and strongly connected components agree under the edge inclusions in Lemma 30. The finite reference checks both Figure 5 target batches and the discrepancy in the first-stage graph. Remaining proof work covers derivation of the reachability oracle and the second-stage parent characterization under the model assumptions. [Mokhtarian et al., JMLR 2023](papers/mokhtarian-et-al-2023-cyclic-experiment-design.md) |
| `cyclic_markov_equivalent`, `cyclic_partial_ancestral_graph` | Claassen and Mooij (2023), ordinary d-separation in cyclic directed graphs. | Lean checks the CMAG edge insertions, the restricted reachability search for u-structure entries and facts from Figures 1–3. Equivalence and CPAG completeness remain open in OCS. [Corrected edition and proofs](papers/claassen-mooij-2023-cyclic-equivalence.md) |

The [Kivva et al. Example 2 check](papers/kivva-et-al-2022-general-identifiability.md) compares two models with structural zeros. The gID API assumes a strictly positive observational law.

## Reference results for published algorithms

The Lean checks below state their graph and probability domains. Consult the
[CGA source](https://github.com/snu-causality-lab/cga) for implementation
availability, input restrictions, and release coverage.

| CGA operation | Lean result | Remaining proof |
| --- | --- | --- |
| `id_pruning_plan`, `identify_causal_effect_with_pruning` | Candidate membership, latent projection, Figures 2 and 4, and preservation of the retained law under directed mechanism substitution. | Semi-Markovian latent-source conditions and the intervention reduction. [Tikka–Karvanen](papers/tikka-karvanen-2018-pruning.md) |
| `admg_to_mag` | General ancestry preservation, incomparable bidirected endpoints, and the Figure 2(i) m-separations. | General m-separation preservation and maximality. [Hu–Evans](papers/hu-evans-2020-admg-to-mag.md) |
| `identify_effect_on_treated` | Finite front-door expression, general binary ETT identity from SCM consistency, and conditional ETT equality under treatment-copy substitution. | General identification from the original observational law and graphical nonidentification. [Shpitser–Pearl](papers/shpitser-pearl-2009-effect-on-treated.md) |
| `dag_interventional_essential_graph` | Exact finite reference construction and opposite-orientation witnesses for conservative intervention targets. | Equality of the strong-protection executor to this reference. [Hauser–Bühlmann](papers/hauser-buhlmann-2012-interventional-equivalence.md) |
| `identify_path_specific_effect` | Recanting districts and compatible path-specific formulas in finite binary DAGs with independent vertex noises. | Identification of the district product with hidden confounding. [Shpitser](papers/shpitser-2013-longitudinal-mediation.md) |
| `count_cpdag_dags`, `sample_cpdag_dag` | The 54-DAG replay, forbidden-prefix product bijection, source-clique orientation, and a rank bijection for sums and products. | Arbitrary clique-branch partition and complement permutation counts. [Wienöbst et al.](papers/wienobst-et-al-2023-clique-picking.md) |
| `enumerate_intervention_cut_configurations` | Cut multiplicities sum to the listed DAG count, and the four singleton triangle counts and priors match CGA. | The general correspondence between CGA's Meek-closed extension counts and the source's observational-DAG partition. [Zhou, Elahi and Kocaoglu](papers/zhou-elahi-kocaoglu-2024-bayesian-interventions.md) |
| `nabi_full_law` | No colluding path implies the graph separation for ICIN. The finite full-law recursion follows from ICIN on supported Cartesian strata. | General nonidentification when a colluding path is present. [Nabi et al.](papers/nabi-et-al-2020-missing-data-full-law.md#icin-and-full-law-recovery-on-cartesian-support) |
| `enumerate_tian_constraints` | Finite-factor equalities in Figure 1(a) and the district extraction in Figure 3. | The recursive generator in §4.2. [Tian–Pearl](papers/tian-pearl-2002-verma-constraints.md) |
| `orient_fci_skeleton` | Individual R0–R10 soundness, finite saturation for sound endpoint actions, and preservation of unshielded colliders under the stated completion rules. | Correspondence to CGA's R0–R10 scanner and full invariant-mark completeness. [Zhang](papers/zhang-2008-fci-orientation-rules.md) |

## Cluster-level causal graphs

| CGA operation and source | Lean check and scope |
| --- | --- |
| `project_cluster_dag`, Anand et al. (AAAI 2023), Definition 1 | Quotient edges have cross-block witnesses of the same type. Figure 1(b)–(d) checks both admissible partitions and the directed cycle in (d). The companion records the difference between the printed (d) and the computed quotient. [C-DAG companion](papers/anand-et-al-2023-cluster-dags.md) |
| `learn_cloc`, Anand et al. (NeurIPS 2025), Algorithms 2–3 | The finite checks compare observed CI contrasts with the paper's R0 and R5 premises and replay Figure 4(a). The R5 distinction is between a triplet-local connection mark and the procedure that assigns it from a global CI contrast. [CLOC companion](papers/anand-et-al-2025-cloc.md) |
| `learn_lccloc`, Anand et al. (2026), author report R-149 | Different inclusion-minimal separators can give different unshielded annotations. The R1 example compares the post-R0 CI-skeleton proposal with micro-ancestry. The path-based αC-MAG arc remains open. [LC-CLOC companion](papers/anand-et-al-2026-lccloc.md) |
| `check_cyclic_cluster_do_rule`, Yvernes et al. (NeurIPS 2025), Theorems 2–3 | Fixed cuts and the micro-ancestry-dependent Rule 3 cut preserve marked-edge inclusion and active walks. The topological-order saturation argument uses these facts. Lean checks the edge-inclusion step. [Cyclic C-DAG companion](papers/yvernes-et-al-2025-cyclic-cluster-dags.md) |

The finite separation checks expand each cluster to all of its members.
Each companion gives its Lean build command, source version, and regression
path in [CGA `a55e664`](https://github.com/snu-causality-lab/cga/tree/a55e6643a0b0ff882cd49c9649d0bb91c4e316d0).

## Conditional identification and expert-assisted discovery

The API comparisons use [CGA `a55e664`](https://github.com/snu-causality-lab/cga/tree/a55e6643a0b0ff882cd49c9649d0bb91c4e316d0). The paper companions
give the Lean replay exporters for the fixtures below.

| CGA operation | Lean reference and finite comparison |
| --- | --- |
| `identify_pag_conditional_effect` | R-86 Rule 2 exchange and normalization under the stated support and independence premises. Figure 4(b) gives a line 7 path, Figure 5(a) gives both exchanges, and a separate Figure 5(a) query gives a line 10 failure frame. The Appendix E record gives the remaining exact-query obligations. [CIDP](papers/jaber-et-al-2022-marginal-idp.md) · [Fixture](../replay/fixtures/cidp-figures.json) |
| `anchor_fci_graph_stage` | Non-ancestry gives the target-side arrowhead on a directed/bidirected adjacency. Figure 1(A) checks oracle votes and the three selected cross-group marks. The record gives the vote-count and skeleton conventions of CGA and the authors' RFCI wrapper. [AnchorFCI](papers/ribeiro-et-al-2024-anchor-fci.md) · [Fixture](../replay/fixtures/anchor-fci.json) |
| `score_dc_fci_pag`, `rank_dc_fci_candidates` | Fréchet bounds for a finite conjunction and score examples with supplied posteriors. Conditioning on common hypotheses requires conditional marginals or the certainty premise. CGA ranks by the upper bound. By default, the authors' R search first ranks by products of the aggregated bounds and `1−MSE` scores. [dcFCI](papers/ribeiro-heider-2026-dcfci.md) · [Fixture](../replay/fixtures/dcfci-compatibility.json) |
| `ancestral_relation_posterior`, `rank_ancestral_expert_queries` | Fixed-accuracy report likelihoods, posterior normalization, and prior-predictive weights for the expected-entropy calculation. The fixture gives the exact weights and updated posterior rows used for the finite ranking. [AGFN](papers/da-silva-et-al-2026-agfn.md) · [Fixture](../replay/fixtures/expert-feedback.json) |

## Active causal discovery fixtures

The fixtures give the expected outputs for perfect graphical interventions under each paper's stated assumptions. Build OCS, then run the named Lean exporter in `replay/` with `lake env lean`.

The [follow-up proof scope](active-discovery-followup.md) records the remaining CGA graph contracts, reusable Lean results, and proof obligations.

| Result | Fixture and proof scope |
| --- | --- |
| He–Geng singleton outcomes | `HeGengSingleton.lean` gives DAG blocks, maxima, and exact entropy inputs for Figures 1–4 and Tables 3–7. [Paper record](papers/he-geng-2008-active-learning.md) · [JSON](../replay/fixtures/he-geng-singleton.json) |
| Hauser–Bühlmann OptSingle | `OptSingleFigure3.lean` gives minimax remaining line counts and the targets for Figure 3. The paper record identifies the middle-row discrepancy and distinguishes OptUnb's clique objective. [Paper record](papers/hauser-buhlmann-2014-active-learning.md) · [JSON](../replay/fixtures/opt-single-figure3.json) |
| Choo et al. atomic DAG verification | `ActiveVerificationAndComponentProduct.lean` gives the four-vertex star and cardinality, weight, and affine-weight optima. The general graphical proof connects full verification and minimum vertex cover. [Paper record](papers/choo-shiragur-bhattacharyya-2022-dag-verification.md) · [JSON](../replay/fixtures/active-verification-and-component-product.json) |
| Ghassami et al. singleton coverage | `BudgetedSingletonCoverage.lean` gives the exact Eq. (1) numerators for a three-vertex path. The general submodularity proof uses the singleton union identity as a premise. [Paper record](papers/ghassami-et-al-2018-budgeted-experiment-design.md) · [JSON](../replay/fixtures/budgeted-singleton-coverage.json) |
| Wienöbst et al. interventional component count | `ActiveVerificationAndComponentProduct.lean` gives the blocks of two and four DAGs on a path plus a separate edge and reproduces their component products. [Paper record](papers/wienobst-et-al-2023-clique-picking.md) · [JSON](../replay/fixtures/active-verification-and-component-product.json) |
| Lindgren et al. sparse designs | `LindgrenSparseDesign.lean` gives Algorithm 2's two targets, the exact one-target optimum, and the failure of the printed $73/37$ factor. The general count bounds use the nonisolated support. [Paper record](papers/lindgren-et-al-2018-sparse-intervention-design.md) · [JSON](../replay/fixtures/lindgren-sparse-design.json) |

## Compare the m-separation examples

To reproduce the m-separation and DAG comparisons, use [OCS revision `fb922937`](https://github.com/snu-causality-lab/open-causal-science/tree/fb92293741a2aac754c07193eb369d995d28745b) and its pinned Lean toolchain.

After `lake build`, run the exporter to obtain Lean's verdicts for every legal ordered singleton query on the nine four-vertex graphs in Richardson–Spirtes Figure 9 and Ali–Richardson–Spirtes Figures 4 and 6.

```sh
lake env lean replay/MSeparation.lean > m-separation.json
```

From the CGA v0.2.0a1 checkout with CGA installed, run the [released comparison script](https://github.com/snu-causality-lab/cga/blob/v0.2.0a1/tests/compare_lean_mseparation.py) against this JSON. It evaluates the graphs in CGA's paper fixtures independently. All 432 queries matched in the first comparison. The sequence is ordered by source vertex, target vertex, and conditioning bit mask in the figure's vertex order.

```sh
python tests/compare_lean_mseparation.py /path/to/m-separation.json
```

## Compare the DAG separation queries

The [Boolean implementation](../OpenCausalScience/Graph/MoralizationExecutable.lean) computes the reflexive ancestral set, follows skeleton and co-parent edges, and blocks the conditioned vertices. `Query.dagMoralSeparated_eq_true_iff` proves that its result agrees with the active-path definition. The executable replay enumerates the 64 DAGs on four vertices in one fixed topological order and all pairwise disjoint queries with nonempty endpoint sets.

Use the [same OCS checkout and build](#compare-the-m-separation-examples).

```sh
lake env lean replay/DSeparation.lean > d-separation.json
```

From the CGA v0.2.0a1 checkout with CGA installed, run the [comparison](https://github.com/snu-causality-lab/cga/blob/v0.2.0a1/tests/compare_lean_dseparation.py), which calls `d_separated_sets` through the installed package. All 7,040 queries agreed. The theorem covers arbitrary finite DAGs in Lean. The replay compares the Python implementation on the four-vertex domain.

```sh
python tests/compare_lean_dseparation.py /path/to/d-separation.json
```

## Compare independence maps, ancestral instruments and σ-separation

| Fixture | What to compare |
| --- | --- |
| [DAG independence maps](../replay/fixtures/nandy-independence-map.json) | Check `CI(H) ⊆ CI(G)` with the chain and collider in both roles, and on the descendant-endpoint graph against itself. Match the fixture's witness up to endpoint exchange and conditioning-set order. It must be d-separated in `h` and d-connected in `g`. [Nandy et al., Theorem 4.1](papers/nandy-hauser-maathuis-2018-arges.md#theorem-41) |
| [Ancestral instruments](../replay/fixtures/ancestral-instrument.json) | Compare vertex sets from the 2020 nearest-separator search. Figure 1(B) starts at the outcome and checks relevance and separation after deleting `X → Y`. Figure 2 starts at the outcome and at the candidate instrument, in turn. The linear-SEM covariance implication and running-time bounds remain open in OCS. [Search specification](papers/van-der-zander-textor-liskiewicz-2015-conditional-instruments.md#nearest-separators-and-ancestral-instrument) |
| [σ-separation](../replay/fixtures/sigma-separation.json) | Check eleven Figure 2 queries on the cyclic graph and each of two acyclifications, plus the four-vertex collider regression. Each verdict names its graph and criterion, with `expected_separated: true` for separation. Lean proves correctness of the σ-open-walk search and [agreement with ordinary separation under acyclicity](papers/mooij-claassen-2020-cyclic-fci.md#the-acyclic-equality). General acyclification and FCI guarantees remain open in OCS. [Figure 2](papers/mooij-claassen-2020-cyclic-fci.md#figure-2) |

Use the checked-in fixtures from [OCS `60a1b41`](https://github.com/snu-causality-lab/open-causal-science/tree/60a1b41ff7c0d9e28c0e64d6dd52fdef8f62d821/replay/fixtures) and the [CGA v0.3.0a1 comparison script](https://github.com/snu-causality-lab/cga/blob/v0.3.0a1/tests/compare_lean_graph_operations.py). From the CGA checkout at that tag, activate a Python virtual environment before running the comparison.

```sh
python -m pip install .
python tests/compare_lean_graph_operations.py /path/to/open-causal-science/replay/fixtures
```

The script reports 3 independence-map comparisons, 3 instrument comparisons and 35 separation comparisons. The separation total covers 12 public σ-separation verdicts, 22 public m-separation verdicts on acyclifications and one ordinary m-separation verdict obtained with an internal function on the cyclic input.

To regenerate the JSON, run the exporters from the OCS checkout at `60a1b41` after `lake build`. Pass the resulting directory to the same CGA command.

```sh
fixture_dir=$(mktemp -d)
lake env lean replay/NandyIndependenceMap.lean > "$fixture_dir/nandy-independence-map.json"
lake env lean replay/AncestralInstrument.lean > "$fixture_dir/ancestral-instrument.json"
lake env lean replay/SigmaSeparation.lean > "$fixture_dir/sigma-separation.json"
```

## Compare LWF and AMP chain graphs

[Chain-graph fixtures](../replay/fixtures/chain-graphs.json) use the same
labelled graph for LWF moral separation and AMP simple-trail checks under
the corrected Levitz Table 2. Four separator rows compare the LWF boundary
search on the fixed ancestral moral graph with exhaustive subsets in the
original graph. Accept any member of `expected_minimal_separators`. In
`lean_result`, `[]` is a valid empty separator and `null` means failure.

Lean proves [LWF moral reachability](papers/frydenberg-1990-chain-graph-markov.md),
[AMP interior activation](papers/levitz-et-al-2001-amp-p-separation.md),
and [minimal boundary search on a fixed undirected graph](../OpenCausalScience/Graph/SeparatorBoundary.lean).
The AMP whole-trail test and the LWF reduction to the fixed graph have
fixture checks. Their general correctness remains open in OCS.

To regenerate this fixture, write it to the same output directory.

```sh
lake env lean replay/ChainGraphs.lean > "$fixture_dir/chain-graphs.json"
```

Add `--chain-graphs` to the [CGA comparison above](#compare-independence-maps-ancestral-instruments-and-σ-separation). Expect 20 additional comparisons across eight separation queries with two criteria each and four minimal LWF separator queries.

## Compare dynamic policies and transport

[Dynamic-policy and transport fixtures](../replay/fixtures/dynamic-policy-and-transport.json)
store probabilities as exact rational strings. In
[Tian Figure 3](papers/tian-2008-dynamic-plans.md), `observed_joint` keys
follow `Z1, X1, Z2, X2, Z3, X3, Y`. In
[Pearl–Bareinboim Figure 4(a)](papers/pearl-bareinboim-2014-external-validity.md),
`source_joint` has rows `Z` and columns `Y`, both in order `[0, 1]`.
A `null` transported risk indicates missing source support in a
positive-weight target stratum.

Run from the repository root after `lake build`. The command checks both
fixtures in Lean and prints one JSON object for comparison with the
saved fixture.

```sh
lake env lean replay/DynamicPolicyAndTransport.lean
```

## Compare the mixed-graph arrival search

The exporter enumerates the 64 three-vertex ADMGs in one fixed topological
order, the 72 three-vertex ancestral graphs, and two four-vertex graphs.
The four-vertex inputs exercise a bow and collider descendants, and an
ancestral graph with an undirected edge. It evaluates every legal
pairwise disjoint set query with nonempty endpoints on each graph.

```sh
lake env lean replay/MixedSeparation.lean > mixed-separation.json
```

Run the [mixed-graph comparison script from CGA source revision `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/compare_lean_mixed_separation.py)
in a Python environment with the [v0.2.0a1 wheel](https://github.com/snu-causality-lab/cga/releases/tag/v0.2.0a1) installed.
It compares the Lean output with the wheel's public `m_separated_sets` API and
an independent oracle that enumerates simple edge-marked paths.

```sh
python tests/compare_lean_mixed_separation.py /path/to/mixed-separation.json
```

## Compare path queries and LLC direct effects

The [fixture](../replay/fixtures/path-queries-and-llc.json) gives
two versions of the shortcut answer in
[Bello and Honorio's Figure 2](papers/bello-honorio-2018-interventional-path-queries.md#three-vertex-path-queries).
Both yield the three-vertex chain. The
[LLC feedback example](papers/hyttinen-eberhardt-hoyer-2012-llc-direct-effects.md#rational-feedback-example)
supplies three canonical singleton experiments and checks six exact
direct coefficients, including two zeroes. The fixture encodes each
effect and coefficient as a source label, a destination label, and a
rational string.

Install CGA from [source revision `a55e664`](https://github.com/snu-causality-lab/cga/tree/a55e6643a0b0ff882cd49c9649d0bb91c4e316d0) in the Python
environment. Run from the OCS root after `lake build`.

```sh
fixture_dir=$(mktemp -d)
lake env lean replay/PathQueriesAndLLC.lean > "$fixture_dir/path-queries-and-llc.json"
python replay/compare_cga_path_queries_and_llc.py "$fixture_dir/path-queries-and-llc.json"
```

## Compare constrained minimal m-separators

The [mixed-graph implementation](../OpenCausalScience/Graph/MixedSeparators.lean)
proves that an output separates the endpoints and is inclusion-minimal among
sets containing every required vertex and contained in the allowed set. A
missing output rules out every separator in that interval. The finite
comparison checks the public CGA result and the Lean result against literal
marked paths and independent subset enumeration. It covers 3,652 queries
on 138 mixed graphs, including ADMGs with bows and ancestral graphs with
undirected edges.

Install [CGA `61cc073`](https://github.com/snu-causality-lab/cga/tree/61cc073a94cba296da1a539e0325eec16d5e355c) into the Python environment used for the replay. Use the same CGA checkout for `--cga-checkout`, which supplies the fixture helper from its `tests/` directory. From [OCS `42edd38`](https://github.com/snu-causality-lab/open-causal-science/tree/42edd38), run the exporter and comparison after `lake build`.

```sh
lake env lean replay/MixedSeparators.lean > mixed-separators.json
python replay/compare_cga_separators.py mixed-separators.json --cga-checkout /path/to/cga
```

Both searches expand ADMGs into latent DAGs and augment ancestral graphs directly. The comparison accepts any result in the full set of minimal outputs and reports how many results agree with the simple-path subset oracle.

Add `--check-search` to compare both separator iterators and the exact rational minimum-cost output on the same queries. The [separator search companion](papers/van-der-zander-et-al-2019-separator-search.md) gives the objective, hard-constraint reduction and limits of the replay.

## Data fusion and identification extensions

| CGA operation | Lean result |
| --- | --- |
| `plan_ancestral_source_pruning` | Input restriction, proper-ancestor guard, finite structural equality, finite independent extension and the Figure 2(a) rejection. [Tabell et al.](papers/tabell-et-al-2026-clustering-and-pruning.md) |
| `check_kernel_derivation` | Five local rules, their composition under the local semantic premises, and the Figure 8 selected-observation and transported-experiment trace. [do-search](papers/tikka-et-al-2021-do-search.md) |
| `functional_conditioning_closure`, `functional_latent_projection`, `identify_effect_with_hidden_functional_variables` | Least closure, edge elimination and the Figures 2–4 graph comparisons. [Chen–Darwiche](papers/chen-darwiche-2024-functional-dependencies.md) |
| `context_selected_g_formula` | Finite kernel substitution with parent overlap and an exact counterexample under marginal selector support alone. [Lee et al.](papers/lee-ghassami-shpitser-2024-systematic-selection.md) |
| `periodic_admg_segment` | Translation of lagged edges and the Figure 3 hedge comparisons. The general finite-window reduction remains open. [Jahn et al.](papers/jahn-karnik-schulman-2025-causal-time-series-identification.md) |
| `stochastic_rule_two_checks`, `reduce_monotone_binary_pair` | Figure 3 separation tests for both policies and finite event reduction for an ordered pair of binary responses. [Stochastic interventions](papers/correa-bareinboim-2020-stochastic-interventions.md) · [Monotonicity](papers/maiti-et-al-2025-monotonicity-counterfactuals.md) |
| `check_instrumental_cutset`, `instrumental_cutset_minor_ratio` | Figure 2(b), the covariance-column identity and an exact determinant ratio. [Kumor et al.](papers/kumor-et-al-2019-instrumental-cutsets.md) |

To compare the stochastic Rule 2 and monotone event fixtures, install CGA
and run these commands from the OCS root.

```sh
lake env lean replay/StochasticMonotoneRules.lean > /tmp/ocs-stochastic-monotone-rules.json
python3 replay/compare_cga_stochastic_monotone_rules.py /tmp/ocs-stochastic-monotone-rules.json
```

## Compare constrained front-door search

The replay compares Lean and CGA on 12,416 queries over the 64 four-vertex
DAGs in one fixed topological order. Each vertex is a treatment, an outcome,
a required mediator, an optional mediator, or excluded. Queries have nonempty
treatment and outcome sets. The comparison distinguishes an empty set from
the absence of a set.

Install a CGA checkout that exports `find_frontdoor_adjustment_set` in the
Python environment running the comparison. Run the replay from the Lean
project root after `lake build`.

```sh
lake env lean replay/Frontdoor.lean > frontdoor.json
python replay/compare_cga_frontdoor.py frontdoor.json
```

## Verification at CGA `61cc073`

The OCS source at `42edd38` built with Lean 4.36.0. All 1,113 axiom
reports, including 59 additions, used at most the standard Lean axioms.
The joint-IDA and separator comparisons used CGA `61cc073`.
The [original comparison report](https://github.com/snu-causality-lab/open-causal-science/blob/fdaf320323c43f1b570a5f7e59ac8367c0f8b3e2/docs/cga.md#verification-at-cga-61cc073)
records 247 passes and one skip for the focused CGA Python tests.
The native comparisons checked [MAG equivalence](papers/ali-richardson-spirtes-2009-mag-equivalence.md#appendix-decision-procedure)
and [LEG enumeration](papers/zhang-spirtes-2005-legitimate-mark-changes.md#class-legs-and-reverse-search)
against independent finite oracles.

## Compare joint-IDA counts

With CGA at `61cc073` installed, run the standalone [DAG enumeration](../replay/compare_cga_joint_ida.py). It groups labelled DAGs by skeleton and unshielded colliders and counts the joint parent tuples in each class directly. It also checks Nandy et al.'s Figure 2.

```sh
python replay/compare_cga_joint_ida.py
```
