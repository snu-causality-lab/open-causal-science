"""Compare CGA against the stochastic and monotonicity Lean replay."""

from argparse import ArgumentParser
from dataclasses import asdict
import json
from pathlib import Path

from causal_graph_algorithms.directed_bidirected import (
    AcyclicDirectedBidirectedGraph,
    DirectedBidirectedGraph,
)
from causal_graph_algorithms.monotone_counterfactual import reduce_monotone_binary_pair
from causal_graph_algorithms.stochastic_interventions import stochastic_rule_two_checks


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    fixture = json.loads(parser.parse_args().fixture.read_text())

    def graph(data: dict) -> AcyclicDirectedBidirectedGraph:
        return AcyclicDirectedBidirectedGraph.from_graph(DirectedBidirectedGraph(**data))

    for case in fixture["stochastic_rule_two"]:
        passed = stochastic_rule_two_checks(
            graph(case["before"]), graph(case["after"]), outcome=case["outcome"],
            changed=case["changed"], given=case["given"],
        )
        if list(passed) != case["checks"]:
            raise ValueError(f"stochastic separation mismatch on {case['name']}")
    for case in fixture["binary_monotonicity_reduction"]:
        lower, upper, difference = (
            case["lower_value"], case["upper_value"], case["difference_value"],
        )
        terms = reduce_monotone_binary_pair(lower, upper, difference_value=difference)
        if [asdict(term) for term in terms] != case["terms"]:
            raise ValueError(f"monotonicity reduction mismatch on {(lower, upper, difference)}")

    print(
        f"{len(fixture['stochastic_rule_two'])} separation cases and "
        f"{len(fixture['binary_monotonicity_reduction'])} binary reductions match"
    )


if __name__ == "__main__":
    main()
