# Van der Zander, Textor and Liśkiewicz (2015), conditional instruments

<!-- topic: Linear graphical models -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Section 3 example](#graph-examples) · The text says that $Z_1$ and $X$ are initially independent, but the DAG has $Z_1 \to X$; the marginally independent pair is $Z_2$ and $X$.

For an arrow $X \to Y$ in a DAG with measured variables $M$, Theorem 3.4 equates the existence of a conditional instrument and of an ancestral instrument. Section 4 uses nearest separators to search for ancestral instruments. Theorem 4.6 establishes that deciding whether a given $Z$ is a conditional instrument is NP-complete. [IJCAI 2015](https://www.ijcai.org/proceedings/2015/457) · [Definition 3.2](https://ijcai.org/proceedings/2015/0457.pdf#page=2) · [Definition 3.3 and Theorem 3.4](https://ijcai.org/proceedings/2015/0457.pdf#page=3) · [Section 4](https://ijcai.org/proceedings/2015/0457.pdf#page=4)

## Conditional and ancestral instruments

[ConditionalInstrument.lean](../../OpenCausalScience/Papers/VanDerZanderEtAl2015/ConditionalInstrument.lean) states both definitions for a single instrument $Z$ in an OCS `DAG`. The graph $G^c$ is `G.deleteArrow x y`. Covariates are measured non-descendants of $Y$; the DAG may contain latent vertices. The source states condition (a) as "$Z$ correlates with $X$ conditioned on $W$". `IsConditionalInstrument` uses the graphical form of Definition 6.6 in [van der Zander and Liśkiewicz (2020)](van-der-zander-liskiewicz-2020-minimal-separators.md): $W$ does not d-separate $Z$ and $X$ in $G$. `IsAncestralInstrument` adds that every covariate is an ancestor of $Y$ or $Z$ in $G^c$. The source does not name the graph for these ancestors. Ancestors in $G^c$ are ancestors in $G$, so the Lean condition is the stronger reading. It is also the set $\mathrm{An}(Y \cup Z)$ that the nearest separator in $G^c$ uses.

- `conditional_instrument_exists_iff_ancestral` proves Theorem 3.4 for every DAG and arrow; `measured_conditional_instrument_exists_iff_ancestral` restricts both sides to measured instruments. Since the Lean ancestral condition is the stronger reading, Theorem 3.4 also holds with ancestors in $G$.
- `exists_ancestral_of_conditional` adds that the new instrument is the old one or one of its covariates, with a subset of the old covariates. The proof is by induction on the number of covariates, not the path argument of the source. Pick a covariate outside $\mathrm{An}(Y \cup Z)$ with no covariate below it. Either the instrument remains valid without it, or that covariate becomes the instrument for the remaining covariates.
- `correlated_deleteArrow_iff`: under conditions (b) and (c), condition (a) has the same meaning in $G$ and in $G^c$.

## Nearest separators and ANCESTRAL-INSTRUMENT

[NearestSeparator.lean](../../OpenCausalScience/Papers/VanDerZanderEtAl2015/NearestSeparator.lean) defines two noncomputable search specifications, `nearestSep` and `ancestralInstrument`. The nearest-separator specification uses FindNearestSep$(G, Y, Z, \emptyset, R)$ from the 2020 paper and the reachability search verified in [FindMinSepInDAG.lean](../../OpenCausalScience/Papers/VanDerZanderLiskiewicz2020/FindMinSepInDAG.lean). [2020, §5, p. 7](https://proceedings.mlr.press/v115/van-der-zander20a/van-der-zander20a.pdf#page=7) · [Proposition 6.7, p. 9](https://proceedings.mlr.press/v115/van-der-zander20a/van-der-zander20a.pdf#page=9)

- `IsNearestSeparator` restates the definition of §4.1 relative to an allowed set $R$, where the source uses $M$. Condition (ii) quantifies over separators inside $R \cap \mathrm{An}(Y \cup Z)$ and over walks in the moral graph of $\mathrm{An}(Y \cup Z)$. `nearestSep_isNearest`: a returned set satisfies it. This is Lemma 4.1 and Proposition 6.7 without running times. `nearestSep_eq_none_iff` covers the failure case through `find_min_sep_in_dag_correct`.
- `nearest_keeps_connection` transfers condition (ii) to d-connection. Suppose $W_0 \subseteq R \cap \mathrm{An}(Y \cup Z)$ excludes $Y$ and $Z$ and separates them. The nearest separator exists, and every vertex d-connected to $Z$ given $W_0$ stays d-connected to $Z$ given that separator.
- `ancestralInstrument` describes ANCESTRAL-INSTRUMENT using the nearest separator in $G^c$. Its allowed set $R$ is the measured non-descendants of $Y$ in $G$. The specification accepts the separator when it leaves $X$ and $Z$ d-connected, which also excludes a separator containing $X$. `ancestralInstrument_sound`, `ancestralInstrument_complete` and `ancestralInstrument_isSome_iff` prove the correctness conclusion of Theorem 4.3 for $Z \neq X$. `not_ancestral_of_treatment_mem` proves Corollary 4.2.
- `ancestralInstrument_of_conditional` combines Theorems 3.4 and 4.3. `exists_conditional_iff_search` is the existence part of Corollary 4.5: some measured $Z \neq X$ is accepted exactly when a measured conditional instrument exists.

Corollary 4.4 describes the output of the 2015 procedure and is not claimed for `nearestSep`. FindNearestSep keeps every allowed vertex of $\mathrm{An}(Y \cup Z)$ that its search reaches from $Y$, such as a measured parent of $Y$. It can therefore return a nonempty set when $Z$ is an instrument without covariates.

## Coefficient of the arrow

[CoefficientRatio.lean](../../OpenCausalScience/Papers/VanDerZanderEtAl2015/CoefficientRatio.lean) covers the estimate with one covariate. `coefficient_from_partial_covariance` reuses the instrument ratio of [Foygel, Draisma and Drton (2012)](foygel-et-al-2012-half-trek-criterion.md). Suppose the error term of $Y$ has zero partial covariance with $Z$ given $W$ and $X$ has a nonzero one. Then $\mathrm{Cov}(Y, Z \mid W) / \mathrm{Cov}(X, Z \mid W)$ is the coefficient of $X \to Y$. The vanishing partial covariance is a hypothesis. Lean does not derive it from d-separation in $G^c$ for linear models.

For Figure 1(B), `Figure1Coefficients.figure1b_ratio` computes both partial covariances from the structural equations with uncorrelated errors. The ratio is $\gamma$ when $\beta$, $\mathrm{Var}(\varepsilon_W)$ and $\mathrm{Var}(\varepsilon_Z)$ are nonzero. `Figure1Coefficients.unconditional_ratio` gives the bias $\lambda_2 \mu_2 \mu_1 \mathrm{Var}(\varepsilon_W) / \mathrm{Cov}(X, Z)$ of the unconditional ratio. With all coefficients and variances equal to one, `Figure1Coefficients.ones_ratios` gives $4/3$ without conditioning and $1 = \gamma$ given $W$. [Figure 1(B), p. 3243](https://www.ijcai.org/proceedings/2015/0457.pdf#page=1)

## Graph examples

[Examples.lean](../../OpenCausalScience/Papers/VanDerZanderEtAl2015/Examples.lean) evaluates d-separation with the executable query of [Verma and Pearl (1990)](verma-pearl-1990-dag-equivalence.md).

- Figure 1(B): `Figure1.z_instrument_given_w` shows that $Z$ is an ancestral instrument given $W$, and `Figure1.z_not_instrument` shows that $Z$ fails condition (b) without covariates.
- The unnumbered DAG of Section 3, $Z_2 \to W \leftarrow Z_1 \to X \to Y$ with $X \leftarrow U \to Y$ and $U$ latent: `Section3.z2_conditional` shows that $Z_2$ is a conditional instrument given $W$. `Section3.z2_not_ancestral` shows that no covariate set makes $Z_2$ ancestral. `Section3.w_instrument` and `Section3.z1_instrument` give ancestral instruments without covariates. $W$ is the instrument that the proof of `exists_ancestral_of_conditional` produces from $Z_2$.
- The text after this DAG says "even though $Z_1$ and $X$ are initially independent, they (may) become correlated after conditioning". `Section3.marginal_queries` shows that $Z_2$ and $X$ are d-separated by the empty set, while $Z_1$ and $X$ are d-connected. The sentence holds with $Z_2$ in place of $Z_1$.

## Open

The ratio proof covers one covariate. Deriving vanishing partial covariance from d-separation in a linear structural equation model remains open, along with the running time bounds, Corollary 4.4, the complexity result of Theorem 4.6 and sets of instruments.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | IJCAI 2015 and PMLR 115 (2020) | Source comparison of the §3 example, Theorem 3.4 and the search in §4 | `gpt-6.3-astra` | `persistent` | The text names Z₁ as independent of X, despite the direct arrow. The graph gives marginal independence for Z₂ instead. |
