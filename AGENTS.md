# Working in Open Causal Science

Use the [README](README.md) for setup and build commands, the [module guide](docs/structure.md) for contributions, and the [paper records](docs/paper-checks.md) for source versions, theorem assumptions, and verified scope.

- Start a paper task at its record and follow the links to the source and Lean declarations. When reporting a result, name the exact declaration and its assumptions. Describe a finite example as evidence for the inputs it checks.
- Follow [module placement and naming](docs/structure.md). Import the specific module you need, and use the pinned toolchain and Lake manifest. Use publicly accessible source versions and dependency revisions.
- Complete proofs without `sorry`, `admit`, or new axioms. When a result needs an unformalized premise, make the premise explicit and record it in the [paper record](docs/structure.md#paper-records).
- Build changed modules and inspect the axiom reports for affected declarations. Follow the [root or Mathlib build instructions](README.md#run-the-checks) for the package you changed. Use the [paper index generator](docs/structure.md#paper-records) when a paper record changes. Keep build outputs out of commits.
