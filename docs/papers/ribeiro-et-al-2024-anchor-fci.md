# Ribeiro et al. (2024), AnchorFCI

<!-- topic: Discovery -->

[Paper index](../paper-checks.md) ·
[Frontiers in Genetics, 15:1436947](https://doi.org/10.3389/fgene.2024.1436947)

## Ancestry and prescribed marks

Section 2.4.2 divides variables into targets and anchor candidates.
The premise is that no target is an ancestor of a candidate. On an
adjacency in a directed/bidirected graph, this forces an arrowhead at
the target. The mark at the anchor can be a tail or an arrowhead in a
compatible graph. The first/second-set labels in step 3 are reversed
relative to the opening definition. Figure 1(D), the three edge types
listed after step 3, and the author code put the arrowhead at the
target. [Published Figure 1 and §2.4.2, p. 6](https://public-pages-files-2025.frontiersin.org/journals/genetics/articles/10.3389/fgene.2024.1436947/pdf#page=6) ·
[Author code, endpoint assignment](https://github.com/adele/anchorFCI/blob/f9328d1403a742d92ca6e1e0a13015c6bc066570/R/anchorFCI.R#L193-L203)

[AnchorFCI.lean](../../OpenCausalScience/Papers/RibeiroEtAl2024/AnchorFCI.lean)
proves `target_arrowhead_of_nonancestry` on directed/bidirected
adjacencies. It also proves `ancestral_conditioning_allowed`: a
conditioning set contained in the ancestors of the two anchor endpoints
contains only anchors under the non-ancestry premise. For the exclusion
of target-conditioned anchor-pair tests, the paper obtains the
ancestor-set premise for inclusion-minimal DAG separators from Tian,
Paz and Pearl's Theorem 2. In ancestral graphs, van der Zander et al.
state the corresponding anterior-set result. Anteriors reduce to
ancestors when there are no undirected edges. The Lean lemma assumes
the ancestor-set premise and checks admissibility of such a separator.
Correctness of RFCI candidate generation is a separate question.
[Tian, Paz and Pearl (1998), Theorem 2](https://ftp.cs.ucla.edu/pub/stat_ser/r254.pdf#page=6) ·
[van der Zander et al. (2014), Corollary 3.5](https://auai.org/uai2014/proceedings/individuals/209.pdf#page=3)

## Majority vote and implementation scope

Section 2.4.1 resolves an unshielded triple by counting tested
separating sets that contain its middle vertex and those that omit it.
A strict majority containing the middle gives a noncollider. A strict
majority omitting it gives a collider. An equal count leaves the
triple ambiguous. Lean checks these equivalences for the supplied
counts in `majority_equivalences`.
[Published §2.4.1, p. 5](https://public-pages-files-2025.frontiersin.org/journals/genetics/articles/10.3389/fgene.2024.1436947/pdf#page=5)

The CGA graph stage takes distinct accepted sets from the two endpoint
adjacency pools and leaves a triple with no votes ambiguous.
The author code calls `pcalg::rfci.vStruc` with
`version.unf = c(1,1)`. Its `checkTriple` traverses the two pools
separately and, if neither yields a vote, falls back to a collider
decision. `repeated_separator_contrast` checks that accepting the empty
set in both pools and two distinct middle-containing sets once each
gives a tie by occurrences and a noncollider by distinct sets.
`no_votes_contrast` checks the empty-input difference.
[Author code, RFCI call](https://github.com/adele/anchorFCI/blob/f9328d1403a742d92ca6e1e0a13015c6bc066570/R/anchorFCI.R#L71-L97) ·
[pcalg source, checkTriple](https://github.com/cran/pcalg/blob/930fe476875ddc00528dbaacb6f48f2791ab12e3/R/pcalg.R#L3766-L3912)

The paper describes association screening before anchor selection.
The R wrapper expects candidate variables from the caller, keeps
candidates participating in an unambiguous triple by default, and uses
the anchor-pair query restriction from the preliminary skeleton and
RFCI triple pass onward. The CGA graph stage accepts supplied
associations or uses marginal dependence, uses an unrestricted
preliminary PC-stable skeleton, and restricts the second skeleton.
CGA also applies a supplied conditioning-size cap during the vote;
the R wrapper passes its cap to the skeleton search.
These contracts permit targeted comparisons of anchor filtering and
prescribed marks. The full RFCI orientation pass and its conflict
handling are outside the Lean check.
[Author code, CI wrapper and skeleton](https://github.com/adele/anchorFCI/blob/f9328d1403a742d92ca6e1e0a13015c6bc066570/R/anchorFCI.R#L42-L97) ·
[Anchor selection and orientation](https://github.com/adele/anchorFCI/blob/f9328d1403a742d92ca6e1e0a13015c6bc066570/R/anchorFCI.R#L145-L242)

## Figure 1(A) with an exact oracle

The replay uses the eight vertices and directed/bidirected edges
pictured in Figure 1(A). It takes the pictured adjacencies as the
skeleton for the votes and computes accepted sets by m-separation.
The three triples cited for anchor selection give the following
distinct-set counts.

| Triple | Contains middle | Omits middle | Decision |
| --- | ---: | ---: | --- |
| G1, A, C | 4 | 0 | Noncollider |
| G2, D, B | 0 | 8 | Collider |
| G3, B, C | 2 | 0 | Noncollider |

The checks establish marginal dependence on the three cross-group
edges, marginal separation of each anchor pair, and the required
non-ancestry. The three seeded edges are G1 ◦→ A, G2 ◦→ D and
G3 ◦→ B. These agree with the cross-group marks drawn in Figure 1(D).
The exact-oracle counts come from Figure 1(A). Panels (C) and (D)
show the authors' simulated-sample results for 1,000 observations.
[Published Figure 1 and §2.4.2](https://public-pages-files-2025.frontiersin.org/journals/genetics/articles/10.3389/fgene.2024.1436947/pdf#page=6) ·
[Lean replay](../../replay/AnchorFCI.lean) ·
[JSON fixture](../../replay/fixtures/anchor-fci.json)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Frontiers in Genetics 15 (2024), author code f9328d1 | Source comparison of Figure 1, §2.4.2 and endpoint assignments | `gpt-6.3-astra` | `persistent` | The description of step 3 interchanges the set labels. The diagram, allowed marks and code place the forced arrowhead at the target. |
