# Open Causal Science

Open Causal Science is a Lean 4 library of formal definitions, proofs, and examples from research on causal inference, causal discovery, and graphical models. Each paper record gives the source version and assumptions. It links to the Lean proofs and distinguishes general theorems, checks of individual examples, and results that still need formalization.

## Find a result

- [Paper index](docs/paper-checks.md#browse-by-topic) lists the formalizations by topic. Open a paper record to find the theorem, figure, or algorithm it covers.
- [Foundations](docs/foundations.md) traces how results build on each other. The [notation guides](docs/notation/README.md) match paper symbols to the Lean definitions.
- [Corrections and counterexamples](docs/paper-checks.md#corrections-and-counterexamples) links the affected statements to their evidence. [Errata reviews](docs/errata.md) distinguish proposed AI-assisted changes from author corrections.
- [Causal Graph Algorithms](docs/cga.md) maps operations in the Python and C library to the corresponding Lean results and example comparisons.

## Try a small example

Install [Elan](https://github.com/leanprover/elan), the Lean toolchain manager, and run the commands below.

```sh
git clone https://github.com/snu-causality-lab/open-causal-science.git
cd open-causal-science
lake build +OpenCausalScience.Examples.DSeparation
```

The build should end with `Build completed successfully`. In [the example](OpenCausalScience/Examples/DSeparation.lean), `collider_separated_given_empty` checks the two parents are d-separated before conditioning, and `collider_connected_given_middle` checks they become connected when the collider is conditioned on. To import and inspect one of these results in your own project, follow the [dependency and import instructions](docs/structure.md#downstream-projects).

## Check a paper result

In Figure 2b of Witte et al. (2020), each of four candidate adjustment sets fails to d-separate `X₂` and `Y` in the proper back-door graph. The [paper companion](docs/papers/witte-et-al-2020-efficient-adjustment.md#figure-2b) explains the graph and links to the [Lean proof](OpenCausalScience/Papers/WitteEtAl2020/Figure2B.lean).

From the same checkout, build the paper's module and inspect the theorem statement.

```sh
lake build OpenCausalScience.Papers.WitteEtAl2020.Figure2B
lake env lean --stdin <<'LEAN'
import OpenCausalScience.Papers.WitteEtAl2020.Figure2B
#check OpenCausalScience.WitteFigure2B.candidateSetsFailToSeparate
LEAN
```

The build checks the proof, and `#check` prints the theorem statement. The list `[some false, some false, some false, some false]` records that d-separation fails for each of the four candidate sets.

## Run the checks

### Root package

Run these commands from the repository root. Elan selects the version in [`lean-toolchain`](lean-toolchain), and the root package uses the bundled Lean standard library.

```sh
lake build
lake env lean OpenCausalScience/Axioms.lean
```

The second command prints the axioms used by the results listed in [`Axioms.lean`](OpenCausalScience/Axioms.lean). The expected dependencies are a subset of `propext`, `Classical.choice`, and `Quot.sound`.

### Mathlib results

The optional [analysis package](analysis/) contains proofs that use Mathlib, including results on causal factors, causal representation learning, and counterfactual fairness. From the repository root:

```sh
cd analysis
lake exe cache get
lake build
lake env lean -DwarningAsError=true FocusedAxioms.lean
```

To work directly on the standalone Counterfactual Structural Causal Bandits package, use [its build instructions](analysis/ctf-scb/README.md).

## Contribute

Start with the [module and paper record guide](docs/structure.md). [`AGENTS.md`](AGENTS.md) gives coding agents the checks to run when they edit the repository.
