# Working in Open Causal Science

Use the [README](README.md) for setup and build commands, the [module guide](docs/structure.md) for contributions, and the [paper records](docs/paper-checks.md) for source versions, theorem assumptions, and verified scope.

- Start a paper task at its record and follow the links to the source and Lean declarations. When reporting a result, name the exact declaration and its assumptions. Describe a finite example as evidence for the inputs it checks.
- Before repeating a paper review, compare the exact edition, claim and reviewer model with its [review history](docs/structure.md#review-history). Record completed reviews and their scope in the paper record.
- For a Markdown fact check, run `python3 scripts/review-status.py` first. Follow the [incremental review instructions](docs/structure.md#incremental-source-checks) to check only the affected claims and record the evidence.
- Follow [module placement and naming](docs/structure.md). Import the specific module you need, and use the pinned toolchain and Lake manifest. Use publicly accessible source versions and dependency revisions.
- Complete proofs without `sorry`, `admit`, or new axioms. When a result needs an unformalized premise, make the premise explicit and record it in the [paper record](docs/structure.md#paper-records).
- Run `lake build <module>` from the relevant package root and inspect the axiom reports for affected declarations. Use the [root](README.md#root-package), [Mathlib](README.md#mathlib-results), or [standalone CTF-SCB](analysis/ctf-scb/README.md) build instructions. Keep build outputs out of commits.
- After changing a [paper record](docs/structure.md#paper-records), run `python3 scripts/build-paper-index.py` and `python3 scripts/build-paper-index.py --check` from the repository root.
