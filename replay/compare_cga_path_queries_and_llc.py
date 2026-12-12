"""Compare the path-query and LLC Lean fixture with CGA support."""

from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import json

from causal_graph_algorithms.interventional_path_queries import (
    learn_interventional_transitive_reduction,
)
from causal_graph_algorithms.llc_direct_effects import LLCExperiment, solve_llc_direct_effects


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    fixture = json.loads(parser.parse_args().fixture.read_text())
    vertices = fixture["vertices"]
    for case in fixture["path_queries"]:
        positive = {(left, right) for left, right in case["positive_answers"]}
        dag = learn_interventional_transitive_reduction(
            vertices, lambda left, right: (left, right) in positive,
        )
        expected = frozenset((left, right) for left, right in case["reduced_edges"])
        if dag.topology.directed != expected:
            raise ValueError(f"path query mismatch for {positive!r}")

    llc = fixture["llc"]
    experiments = tuple(
        LLCExperiment(
            tuple(row["targets"]),
            {(cause, effect): Fraction(value) for cause, effect, value in row["effects"]},
        )
        for row in llc["experiments"]
    )
    result = solve_llc_direct_effects(vertices, experiments)
    expected_coefficients = {
        (cause, effect, Fraction(value)) for cause, effect, value in llc["coefficients"]
    }
    if result.unresolved or set(result.coefficients) != expected_coefficients:
        raise ValueError(f"LLC coefficient mismatch: {result!r}")
    print(f"{len(fixture['path_queries'])} path-query cases and {len(result.coefficients)} LLC coefficients match")


if __name__ == "__main__":
    main()
