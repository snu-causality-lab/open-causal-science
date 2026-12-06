# Open Causal Science

Open Causal Science is a Lean library for reusing results from published research in causal inference, causal discovery, and statistical graphical models. Each paper companion links the source version to the Lean statements, states the assumptions, and distinguishes general proofs, concrete examples checked in Lean, and open questions.

## Browse the formalizations

- [Paper index](docs/paper-checks.md#browse-by-topic) covers graphical Markov models, adjustment, identification, discovery, selection, missing data, and more.
- [Foundations](docs/foundations.md) traces results and their mathematical dependencies. The [module guide](docs/structure.md) shows which Lean modules to import and how to [reuse them in another project](docs/structure.md#downstream-projects).
- [Notation](docs/notation/README.md) compares the symbols and assumptions used in adjustment, fixed-graph identification, and PAG/MAG equivalence.
- [Corrections and counterexamples](docs/paper-checks.md#corrections-and-counterexamples) links specific statements to the evidence. The [errata reviews](docs/errata.md) document what the Lean checks cover in author-posted revisions.
- [Causal Graph Algorithms (CGA)](docs/cga.md) connects implementation operations to Lean reference results and records where the executable outputs were compared.

The library includes finite results on [directed Markov factorization](docs/papers/lauritzen-et-al-1990-directed-markov-fields.md) and [Tian and Pearl’s Q-decomposition](docs/papers/tian-pearl-2003-q-decomposition.md). The formalizations of [GRaSP](docs/papers/lam-et-al-2022-grasp.md) and [BOSS](docs/papers/andrews-et-al-2023-boss.md) both use [Chickering’s DAG inclusion transformation](docs/papers/chickering-2002-greedy-equivalence-search.md#the-inclusion-transformation).

## Run the checks

Install [Elan](https://github.com/leanprover/elan) and run these commands from the project root. The root package uses Lean’s bundled standard library. Elan selects the version pinned in [`lean-toolchain`](lean-toolchain).

```sh
lake build
lake env lean OpenCausalScience/Axioms.lean
```

The second command prints the transitive axiom dependencies of the declarations listed in [`Axioms.lean`](OpenCausalScience/Axioms.lean). The expected dependencies are a subset of Lean’s standard `propext`, `Classical.choice`, and `Quot.sound`.

### Mathlib developments

The optional [analysis package](analysis/) adds Mathlib-based formalizations, including results on causal factors, causal representation learning, and counterfactual fairness. Run these commands from the project root.

```sh
cd analysis
lake exe cache get
lake build
lake env lean -DwarningAsError=true FocusedAxioms.lean
```

The [Counterfactual Structural Causal Bandits package](analysis/ctf-scb/README.md) has its own build instructions. Its [paper companion](docs/papers/park-lee-2026-ctf-scb.md) describes the checked results from the proceedings and the authors’ public follow-up.
