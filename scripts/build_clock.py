"""Regenerate the 120-state table in Thirty/Clock.lean (stdlib only)."""
import argparse
from pathlib import Path

K = 6
B = 2**K
FULL = (1 << B) - 1
EVEN = FULL // 3


def step(mask, bit):
    if not bit and mask & EVEN and mask & ~EVEN:
        return None
    out = 0
    for row in range(B):
        if mask >> row & 1:
            for z in (0, 1):
                nxt = (2*row + bit) ^ (row | row >> 1 | z << (K-1))
                out |= 1 << (nxt % B)
    return out


def table():
    masks = [FULL]
    lookup = {FULL: 0}
    edges = []
    for mask in masks:
        row = []
        for bit in (0, 1):
            child = step(mask, bit)
            if child is None:
                row.append(-1)
            else:
                if child not in lookup:
                    lookup[child] = len(masks)
                    masks.append(child)
                row.append(lookup[child])
        edges.append(row)
    assert len(masks) == 812
    # Minimize the partial automaton, retaining the next white output.
    part = [0] * len(masks) + [-1]
    while True:
        classes = {}
        updated = []
        for mask, (a, b) in zip(masks, edges):
            key = (part[a], part[b], int(not (mask & EVEN)))
            updated.append(classes.setdefault(key, len(classes)))
        updated.append(-1)
        if part == updated:
            break
        part = updated
    assert len(classes) == 120
    envelopes = [0] * len(classes)
    for mask, q in zip(masks, part):
        envelopes[q] |= mask
    # Long exact path counts approximate a positive eigenvector.
    counts = [1] * len(classes) + [0]
    for _ in range(450):
        counts = [counts[a]+counts[b] for a, b, _ in classes] + [0]
    weight = [10**12 * count // max(counts) for count in counts]
    rows = []
    for q, (a, b, obs) in enumerate(classes):
        total = weight[a]+weight[b]
        assert 1507962*weight[q] <= 1000000*total <= 1507963*weight[q]
        assert weight[q] >= weight[0]
        for bit, child in enumerate((a, b)):
            if child != -1:
                assert not step(envelopes[q], bit) & ~envelopes[child]
        rows.append(f"  ⟨0x{envelopes[q]:016x}, {a+1}, {b+1}, {str(bool(obs)).lower()}, {weight[q]}⟩")
    return ",\n".join(rows), list(classes)


def check(path, rows, edges):
    source = path.read_text()
    expected = "def rows : List Node := [dead,\n" + rows + "\n]"
    if expected not in source:
        raise SystemExit("Clock table differs from the generated certificate.")
    print("All 120 rows agree. The counts below come from the Python recurrence.")
    counts = [1] * len(edges) + [0]
    for n in range(1, 257):
        counts = [counts[a]+counts[b] for a, b, _ in edges] + [0]
        if n in (16, 32, 64, 100, 128, 256):
            print(f"N({n}) = {counts[0]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, metavar="CLOCK_LEAN")
    args = parser.parse_args()
    rows, edges = table()
    if args.check is None:
        print(rows)
    else:
        check(args.check, rows, edges)
