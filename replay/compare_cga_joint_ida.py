"""Compare CGA's semi-local joint-IDA counts with independently listed DAGs.

Run with public CGA on PYTHONPATH. The oracle uses only the Python standard
library. CGA is called only to construct the target input and obtain counts.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

from causal_graph_algorithms import CPDAG, EndpointMarkedGraph, Mark, joint_ida_parent_counts


def acyclic(nodes, arrows):
    remaining = set(nodes)
    while remaining:
        roots = remaining - {v for u, v in arrows if u in remaining}
        if not roots:
            return False
        remaining -= roots
    return True


def signature(pairs, arrows):
    skeleton = frozenset(pair for pair in pairs if pair in arrows or pair[::-1] in arrows)
    colliders = frozenset(
        (u, v, w)
        for u, w in pairs
        if (u, w) not in skeleton
        for left, v in arrows
        if left == u and (w, v) in arrows
    )
    return skeleton, colliders


def enumerate_classes(nodes):
    pairs = tuple(combinations(nodes, 2))
    classes = defaultdict(list)
    for states in product((0, 1, 2), repeat=len(pairs)):
        arrows = frozenset(
            pair if state == 1 else pair[::-1]
            for state, pair in zip(states, pairs, strict=True)
            if state
        )
        if acyclic(nodes, arrows):
            classes[signature(pairs, arrows)].append(arrows)
    return classes


def cpdag_from_class(nodes, skeleton, dags):
    arrows = set.intersection(*(set(dag) for dag in dags))
    lines = tuple(pair for pair in sorted(skeleton) if not (pair in arrows or pair[::-1] in arrows))
    edges = [(u, Mark.TAIL, v, Mark.ARROW) for u, v in sorted(arrows)]
    edges += [(u, Mark.TAIL, v, Mark.TAIL) for u, v in lines]
    return CPDAG.from_graph(EndpointMarkedGraph(nodes=nodes, edges=edges)), lines


def components(nodes, lines):
    groups = [{v} for v in nodes]
    for u, v in lines:
        left = next(group for group in groups if u in group)
        right = next(group for group in groups if v in group)
        if left is not right:
            groups.remove(right)
            left.update(right)
    return groups


def parent_counts(dags, treatments):
    return Counter(
        tuple(frozenset(u for u, v in arrows if v == t) for t in treatments)
        for arrows in dags
    )


def compare(nodes):
    comparisons = 0
    nontrivial_factors = 0
    classes = enumerate_classes(nodes)
    for (skeleton, _), dags in classes.items():
        cpdag, lines = cpdag_from_class(nodes, skeleton, dags)
        orientations = [
            (group, len({frozenset((u, v) for u, v in dag if u in group and v in group)
                        for dag in dags}))
            for group in components(nodes, lines)
        ]
        assert prod(count for _, count in orientations) == len(dags)
        for size in range(1, len(nodes) + 1):
            for treatments in combinations(nodes, size):
                untouched = prod(count for group, count in orientations
                                 if group.isdisjoint(treatments))
                actual = joint_ida_parent_counts(cpdag, treatments)
                expected = parent_counts(dags, treatments)
                assert expected == {key: count * untouched for key, count in actual.items()}
                comparisons += 1
                nontrivial_factors += untouched > 1

    if nodes == ("1", "2", "3"):
        skeleton = frozenset({("1", "3"), ("2", "3")})
        dags = classes[(skeleton, frozenset())]
        graph, _ = cpdag_from_class(nodes, skeleton, dags)
        empty, three = frozenset(), frozenset({"3"})
        assert joint_ida_parent_counts(graph, ("1", "2")) == {
            (empty, three): 1,
            (three, empty): 1,
            (three, three): 1,
        }
        assert joint_ida_parent_counts(graph, ("1",)) == {(empty,): 1, (three,): 2}
    return sum(map(len, classes.values())), len(classes), comparisons, nontrivial_factors


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=4, choices=(3, 4))
    args = parser.parse_args()
    for n in range(1, args.max_vertices + 1):
        dags, classes, comparisons, nontrivial = compare(tuple(map(str, range(1, n + 1))))
        print(f"n={n} DAGs={dags} classes={classes} comparisons={comparisons} "
              f"nontrivial_untouched_factors={nontrivial}")


if __name__ == "__main__":
    main()
