#!/usr/bin/env python3
"""Compare the Lean front-door results with the installed CGA package."""

import argparse
from itertools import combinations, product
import json
from pathlib import Path

from causal_graph_algorithms import DAG, DirectedBidirectedGraph, find_frontdoor_adjustment_set


def compare(report: Path) -> int:
    nodes = ("A", "B", "C", "D")
    possible_edges = tuple(combinations(nodes, 2))
    expected_graph_masks = list(range(1 << len(possible_edges)))
    recorded = json.loads(report.read_text(encoding="utf-8"))
    if [mask for mask, _ in recorded] != expected_graph_masks:
        raise ValueError("Expected every ordered four-vertex DAG in mask order")

    queries = {}
    for roles in product(range(5), repeat=len(nodes)):
        if 1 in roles and 2 in roles:
            mask = sum(role * 5 ** index for index, role in enumerate(roles))
            x, y, required, optional = (
                {node for node, role in zip(nodes, roles, strict=True) if role == group}
                for group in range(1, 5)
            )
            queries[mask] = x, y, required, required | optional

    for edge_mask, results in recorded:
        if [mask for mask, _ in results] != sorted(queries):
            raise ValueError(f"Incomplete or unordered queries for edge mask {edge_mask}")
        edges = tuple(edge for index, edge in enumerate(possible_edges) if edge_mask & (1 << index))
        graph = DAG.from_graph(DirectedBidirectedGraph(nodes=nodes, directed=edges))
        for query_mask, result in results:
            x, y, required, allowed = queries[query_mask]
            lean = None if result is None else frozenset(nodes[vertex] for vertex in result)
            cga = find_frontdoor_adjustment_set(
                graph, interventions=x, outcomes=y, required=required, allowed=allowed
            )
            if lean != cga:
                raise ValueError(f"Edges {edges}, query {query_mask}: Lean {lean}, CGA {cga}")
    return len(recorded) * len(queries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(f"Matched {compare(args.report):,} front-door queries.")
