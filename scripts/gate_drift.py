#!/usr/bin/env python3
"""Reproduce the 24-bit labels for Thirty.GateDrift from the pinned PrizeKit."""
import argparse
from pathlib import Path
import re


def exits(source):
    table = source.split("def states : Table :=", 1)[1].split("theorem", 1)[0]
    blocks = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", table)]
    entries = [blocks[i // 256] >> (96 * (i % 256)) for i in range(662)]
    return [[((entry >> offset) & 4095) - 1 for offset in (16, 28)] for entry in entries]


def components(graph):
    """Tarjan's algorithm emits sink components first."""
    index, low, stack, active, parts = {}, {}, [], set(), []

    def visit(i):
        index[i] = low[i] = len(index)
        stack.append(i)
        active.add(i)
        for j in sorted(graph[i], reverse=True):
            if j < 0:
                continue
            if j not in index:
                visit(j)
                low[i] = min(low[i], low[j])
            elif j in active:
                low[i] = min(low[i], index[j])
        if low[i] == index[i]:
            part = []
            while True:
                j = stack.pop()
                active.remove(j)
                part.append(j)
                if i == j:
                    break
            parts.append(sorted(part))

    for i in range(len(graph)):
        if i not in index:
            visit(i)
    return parts


def potential(vertices, edges, sign, scale=1, critical=None):
    """Longest paths for the inequalities P[i] ≥ P[j] + signed cost."""
    p = dict.fromkeys(vertices, 0)
    for _ in vertices:
        old = p.copy()
        for i, j, bit in edges:
            slack = critical is not None and (i, j, bit) not in critical
            p[i] = max(p[i], p[j] + sign * scale * (29 * bit - 7) + int(slack))
        if p == old:
            return p
    return None  # Positive cycle


def labels(graph):
    result, templates = [0] * len(graph), {}
    for index, vertices in enumerate(components(graph)):
        edges = [(i, j, b) for i in vertices for b, j in enumerate(graph[i]) if j in vertices]
        low = potential(vertices, edges, -1) is None
        sign = 1 if low else -1
        p = potential(vertices, edges, sign)
        if p is None:
            raise ValueError("A component admits cycles on both sides of 7/29")
        tight = [[] for _ in graph]
        for i, j, b in edges:
            if p[i] == p[j] + sign * (29 * b - 7):
                tight[i].append(j)
        group = {i: n for n, part in enumerate(components(tight)) for i in part}
        critical = [(i, j, b) for i, j, b in edges if j in tight[i] and group[i] == group[j]]
        # Impose a unit of strict slack away from the extremizing cycles.
        q = potential(vertices, edges, sign, 4, critical)
        if q is None or max(q.values()) > 215:
            raise ValueError("No suitable potential")
        phases = dict.fromkeys(vertices, 0)
        if critical:
            cycle = {i: (j, b) for i, j, b in critical}
            if len(critical) != len(cycle) or len(cycle) != 29:
                raise ValueError("Unexpected tight graph")
            words = {}
            for start in cycle:
                j, word = start, 0
                for k in range(29):
                    j, b = cycle[j]
                    word |= b << k
                if j != start:
                    raise ValueError("Expected a 29-cycle")
                words[start] = word
            j = min(words, key=words.get)
            templates[low] = words[j]
            for k in range(29):
                phases[j] = k
                j, _ = cycle[j]
        for i in vertices:
            result[i] = 2 * index + int(low) + (q[i] << 8) + (phases[i] << 16)
    if templates != {True: 17369353, False: 17318473}:
        raise ValueError("Unexpected cycle templates")
    return [sum(label << (24 * i) for i, label in enumerate(result[k:k + 256]))
            for k in range(0, len(graph), 256)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kit", type=Path, help="Path to the pinned Rule30PrizeKit checkout")
    parser.add_argument("--emit", action="store_true", help="Print the three packed integers")
    args = parser.parse_args()
    path = args.kit / "lean/Ruliology/CellularAutomata/Rule30Certificates/GateCover.lean"
    packed = labels(exits(path.read_text()))
    if args.emit:
        print(*map(hex, packed), sep="\n")
    target = Path(__file__).resolve().parents[1] / "Thirty/GateDrift.lean"
    actual = [int(h, 16) for h in re.findall(r"0x[0-9a-fA-F]+", target.read_text())]
    if packed != actual:
        raise SystemExit("GateDrift.lean has different labels")
    print("Reproduced all 662 labels and both 29-cycle templates.")


if __name__ == "__main__":
    main()
