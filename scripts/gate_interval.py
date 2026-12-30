#!/usr/bin/env python3
"""Check two uniform frequency bounds for a fixed-rank gate path.

Read transitions from the pinned kit and labels from Thirty/GateDrift.lean.
Use the finite Rule 30 strip exclusions to bound runs of tight edges.
All arithmetic is integral. No nonperiodicity of the centre is assumed.
"""
import argparse
from pathlib import Path
import re

from equality_strips import exclude
from gate_drift import exits


def unpack(source: str) -> list[int]:
    blocks = [int(s, 16) for s in re.findall(r"0x[0-9a-fA-F]+", source)]
    return [(blocks[i // 256] >> (24 * (i % 256))) & 0xFFFFFF for i in range(662)]


def blocks(graph, labels, low, cap, numerator, denominator):
    """All tight prefixes, and each such prefix with a final slack edge."""
    sign = 1 if low else -1
    word = 17369353 if low else 17318473
    rank = [label & 255 for label in labels]
    base = [(label >> 8) & 255 for label in labels]
    phase = [label >> 16 for label in labels]
    for start in range(len(graph)):
        if rank[start] % 2 != int(low):
            continue
        i = start
        total = 0
        for _ in range(cap):
            yield start, None, total
            tight = []
            for bit, j in enumerate(graph[i]):
                if j < 0:
                    continue
                if j >= len(graph) or rank[j] > rank[i]:
                    raise ValueError("gate rank increased")
                if rank[j] < rank[i]:
                    continue
                slack = base[i] - base[j] - sign * (116 * bit - 28)
                if slack < 0:
                    raise ValueError("negative slack")
                cost = total + sign * (denominator * bit - numerator)
                if slack:
                    yield start, j, cost
                else:
                    if (phase[i] >= 29 or phase[j] != (phase[i] + 1) % 29
                            or bit != (word >> phase[i]) & 1):
                        raise ValueError("tight edge outside the phase template")
                    tight.append((j, cost))
            if not tight:
                break
            if len(tight) != 1:
                raise ValueError("tight prefix is not deterministic")
            i, total = tight[0]


def certify(graph, labels, low, cap, numerator, denominator):
    items = list(blocks(graph, labels, low, cap, numerator, denominator))
    pot = dict.fromkeys(range(len(graph)), 0)
    pot[None] = 0  # A terminal tight prefix has no continuation.
    for _ in graph:
        changed = False
        for i, j, cost in items:
            if pot[i] < pot[j] + cost:
                pot[i] = pot[j] + cost
                changed = True
        if not changed:
            break
    if any(pot[i] < pot[j] + cost for i, j, cost in items):
        raise ValueError("block inequalities failed")
    return len(items), max(pot.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kit", type=Path, help="pinned Rule30PrizeKit checkout")
    args = parser.parse_args()
    table = args.kit / "lean/Ruliology/CellularAutomata/Rule30Certificates/GateCover.lean"
    graph = exits(table.read_text())
    path = Path(__file__).resolve().parents[1] / "Thirty/GateDrift.lean"
    labels = unpack(path.read_text())
    for low, mask, width, numerator, denominator, expected in [
        (True, 17369353, 15, 13, 55, (61, 1972, 78)),
        (False, 17318473, 28, 25, 103, (99, 4375, 190)),
    ]:
        cap = exclude(mask, width) // 2 + 1
        count, bound = certify(graph, labels, low, cap, numerator, denominator)
        if (cap, count, bound) != expected:
            raise SystemExit(f"unexpected certificate {(cap, count, bound)}")
        side = "low" if low else "high"
        print(f"{side}, cap {cap}, {count} inequalities, ratio {numerator}/{denominator}, bound {bound}")


if __name__ == "__main__":
    main()
