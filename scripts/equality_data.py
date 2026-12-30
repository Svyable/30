"""Pack eastern covers and one-step pruning ranks for EqualityGraph."""
from equality_strips import seed, expand, Graph
from pathlib import Path


def prune(graph, limit):
    """Alternate source and sink pruning, retaining bounded intermediate layers."""
    alive = set(range(len(graph.labels)))
    tags = [None] * len(alive)
    left = right = 0
    while len(alive) > limit:
        incoming = {j for i in alive for j in graph.edges[i]}
        after_left = alive & incoming
        after_right = {i for i in alive if any(j in alive for j in graph.edges[i])}
        if after_left == after_right == alive:
            break
        if len(after_left) <= len(after_right):
            for i in alive - after_left:
                tags[i] = -left - 1
            alive = after_left
            left += 1
        else:
            for i in alive - after_right:
                tags[i] = -right - 71
            alive = after_right
            right += 1
    if left > 70 or right > 70:
        raise ValueError("pruning exceeds rank capacity")
    nodes = sorted(alive)
    ids = {i: k for k, i in enumerate(nodes)}
    nxt = Graph(
        [graph.labels[i] for i in nodes],
        [[ids[j] for j in graph.edges[i] if j in alive] for i in nodes],
    )
    for i in nodes:
        tags[i] = ids[i]
    return nxt, tags, left, right


def pack():
    rows = []
    starts = []
    left = [0]*28
    right = [0]*28
    for bits, width in [(17369353, 15), (17318473, 28)]:
        g = seed(bits)
        starts.append(70 + len(rows))
        depth = 0
        while g.labels:
            depth += 1
            base = 70 + len(rows)
            ng, tags, l, r = prune(expand(g), 400 if depth + 1 < width else 0)
            left[depth] = max(left[depth], l)
            right[depth] = max(right[depth], r)
            for i, (a, b) in enumerate(g.labels):
                step = [0, 0]
                for j in g.edges[i]:
                    y = g.labels[j][1]
                    if step[y]:
                        raise ValueError("ambiguous next bit")
                    step[y] = base + j
                ext = [v + base + len(g.labels) if v >= 0 else v for v in tags[2*i:2*i+2]]
                rows.append([depth, a, b, *step, *ext])
            g = ng
    top = 70 + len(rows)
    values = [0] * 70
    for d, a, b, i, j, x, y in rows:
        def tag(v):
            if v >= 0:
                return v
            if v >= -70:
                return -1-v
            return top + 140 + v
        values.append(d + (a << 5) + (b << 6) + (i << 8) + (j << 22) +
                      (tag(x) << 36) + (tag(y) << 50))
    if max(values) >= 1 << 64 or top + 70 > 16384:
        raise ValueError("packing overflow")
    def prefix(costs):
        return sum(sum(costs[:i+1]) << (10*i) for i in range(28))
    return starts, values, prefix(left), prefix(right)


def render(values):
    blocks = [
        sum(v << (64 * k) for k, v in enumerate(values[i:i+128]))
        for i in range(0, len(values), 128)
    ]

    def rec(lo, hi, pad):
        if lo + 1 == hi:
            return pad + hex(blocks[lo])
        mid = (lo + hi) // 2
        return (f"{pad}if i < {mid*128} then\n" + rec(lo, mid, pad+"  ") +
                f"\n{pad}else\n" + rec(mid, hi, pad+"  "))

    return rec(0, len(blocks), "  ")


if __name__ == "__main__":
    starts, values, left, right = pack()
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the committed table")
    args = parser.parse_args()
    path = Path(__file__).resolve().parents[1] / "Thirty/EqualityData.lean"
    source = ("module\n\n@[expose] public section\nnamespace Thirty.EqualityGraph\n\n"
                    f"def top : Nat := {len(values)}\n"
                    f"def start (high : Bool) := if high then {starts[1]} else {starts[0]}\n\n"
                    f"def frontCost (d : Nat) := Nat.land (Nat.shiftRight {hex(left)} (10*d)) 1023\n"
                    f"def backCost (d : Nat) := Nat.land (Nat.shiftRight {hex(right)} (10*d)) 1023\n\n"
                    "set_option maxRecDepth 8192 in\ndef table (i : Nat) : Nat :=\n" +
                    render(values) + "\n\nend Thirty.EqualityGraph\n")

    if args.check:
        if path.read_text() != source:
            raise SystemExit("Equality graph table mismatch")
        print(f"Reproduced {len(values)-70} equality graph states")
    else:
        path.write_text(source)
