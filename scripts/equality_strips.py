#!/usr/bin/env python3
"""Finite strip check for each 29-sample equality word of GateDrift.

Uses the Rule 30 local equation directly.  No SAT solver or external data.
Every vertex reached at width w encodes a phase and bits in columns 1..w.
Its label stores only columns w-1 and w (including the driven centre at
width 1).  Vertices with equal labels are kept distinct.

If a trajectory has L consecutive ticks in G, extending each row one
position right gives a path of the same length in expand(G).  Removing all
sources simultaneously leaves a path shorter by one tick at the beginning.
Removing all sinks loses one tick at the end.  Once no vertices remain,
the sum of all losses plus one is a forbidden tick count.  This is a finite
proof of exclusion for any eastern initial row, not a seeded simulation.
"""
from __future__ import annotations

import argparse
from typing import NamedTuple


class Graph(NamedTuple):
    labels: list[tuple[int, int]]
    edges: list[list[int]]


def seed(word: int) -> Graph:
    phases = [
        (p, x)
        for p in range(58)
        for x in ((0, 1) if p % 2 else ((word >> (p // 2)) & 1,))
    ]
    return Graph(
        [(p % 2, x) for p, x in phases],
        [[j for j, (q, _) in enumerate(phases) if q == (p + 1) % 58] for p, _ in phases],
    )


def expand(g: Graph) -> Graph:
    # x is the new rightmost bit, y the bit just below x.  If x = 1
    # then y = b xor 1 regardless of the next unseen cell.
    return Graph(
        [(b, x) for _, b in g.labels for x in (0, 1)],
        [
            [
                2 * j + y
                for j in g.edges[i]
                for y in (0, 1)
                if g.labels[j][1] == (a ^ (b | x)) and (not x or y != b)
            ]
            for i, (a, b) in enumerate(g.labels)
            for x in (0, 1)
        ],
    )


def trim(g: Graph, limit: int) -> tuple[Graph, int, int]:
    live = set(range(len(g.labels)))
    left = right = 0
    # Stopping early at intermediate widths shortens both end losses.
    # The cap is only a heuristic. Every deletion must be justified.
    while len(live) > limit:
        incoming = {j for i in live for j in g.edges[i]}
        after_left = live & incoming
        after_right = {i for i in live if any(j in live for j in g.edges[i])}
        if after_left == after_right == live:
            break
        if len(after_left) <= len(after_right):
            live = after_left
            left += 1
        else:
            live = after_right
            right += 1
    order = sorted(live)
    index = {i: k for k, i in enumerate(order)}
    return Graph(
        [g.labels[i] for i in order],
        [[index[j] for j in g.edges[i] if j in live] for i in order],
    ), left, right


def exclude(word: int, width: int, verbose: bool = False) -> int:
    g = seed(word)
    loss = 0
    for w in range(2, width + 1):
        g, left, right = trim(expand(g), 0 if w == width else 4096)
        loss += left + right
        if verbose:
            print(f"width {w:2}, retained {len(g.labels):4}, removed {left:3} + {right:3} ticks")
        if not g.labels:
            # n samples including the following black ticks provide 2*n rows.
            return loss
    raise RuntimeError(f"no exclusion at width {width}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    for word, width, expected in [(17369353, 15, 120), (17318473, 28, 196)]:
        loss = exclude(word, width, args.verbose)
        if loss != expected:
            raise SystemExit(f"unexpected loss {loss} for mask {word}")
        print(f"mask {word}, width {width}, loss {loss}, forbidden at {loss // 2 + 1} samples")
