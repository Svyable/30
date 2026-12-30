"""Pack eastern covers and one-step pruning ranks for EqualityGraph."""
from equality_strips import seed, expand, Graph
from pathlib import Path


def prune(graph):
    alive = set(range(len(graph.labels)))
    tags = [None] * len(alive)
    for d in (0, 1):
        for rank in range(71):
            if d == 0:
                keep = alive & {j for i in alive for j in graph.edges[i]}
            else:
                keep = {i for i in alive if any(j in alive for j in graph.edges[i])}
            if keep == alive:
                break
            if rank >= 70:
                raise ValueError("pruning exceeds 70 ticks")
            for i in alive - keep:
                tags[i] = -rank - 1 if d == 0 else -71 - rank
            alive = keep
    nodes = sorted(alive)
    ids = {i: k for k, i in enumerate(nodes)}
    nxt = Graph(
        [graph.labels[i] for i in nodes],
        [[ids[j] for j in graph.edges[i] if j in alive] for i in nodes],
    )
    for i in nodes:
        tags[i] = ids[i]
    return nxt, tags


def pack():
    rows = []
    starts = []
    for bits in (17369353, 17318473):
        g = seed(bits)
        starts.append(70 + len(rows))
        depth = 0
        while g.labels:
            depth += 1
            base = 70 + len(rows)
            ng, tags = prune(expand(g))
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
    return starts, values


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
    starts, values = pack()
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the committed table")
    args = parser.parse_args()
    path = Path(__file__).resolve().parents[1] / "Thirty/EqualityData.lean"
    source = ("module\n\n@[expose] public section\nnamespace Thirty.EqualityGraph\n\n"
                    f"def top : Nat := {len(values)}\n"
                    f"def start (high : Bool) := if high then {starts[1]} else {starts[0]}\n\n"
                    "set_option maxRecDepth 8192 in\ndef table (i : Nat) : Nat :=\n" +
                    render(values) + "\n\nend Thirty.EqualityGraph\n")

    if args.check:
        if path.read_text() != source:
            raise SystemExit("Equality graph table mismatch")
        print(f"Reproduced {len(values)-70} equality graph states")
    else:
        path.write_text(source)
