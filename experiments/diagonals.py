"""Replay the diagonal test. Only Python integers, no Lean checkpoints."""
from functools import lru_cache
import json
import math


def step(row):
    # Site x is bit offset-x. Increase the offset by one at each tick.
    return row ^ ((row << 1) | (row << 2))


def trace(row, offset, length):
    bits = bytearray()
    for t in range(length):
        bits.append((row >> (offset+t)) & 1)
        row = step(row)
    return bits


def pack(seq):
    return int(''.join(map(str, seq)), 2)


def corr(word, n, h):
    if h >= n:
        return 0
    return n-h-2*((word ^ (word >> h)) & ((1 << (n-h))-1)).bit_count()


def audit(depth=192):
    """Run the actual cropped rows without using the correlation formula."""
    raw = trace(1, 0, 2*depth+7)
    totals = [0]*(depth+1)
    row = 1
    for _ in range(6):
        row = step(row)
    pairs = 0
    for d in range(1, depth+1):
        pivot = (row >> (2*d+5)) & 1
        assert (step(row) >> (2*d+6)) & 1 == 1-pivot
        for t, x in [(d+5, row), (d+6, step(row))]:
            sign = 1 - 2*((x >> (t+d)) & 1)
            crop = (x >> (t-d)) & ((1 << (2*d))-1)
            out = trace(crop, d, d+1)
            assert out[:-1] == raw[t:t+d]
            assert out[-1] ^ raw[t+d] == (sign == -1)
            for h in range(1, d+1):
                if out[d-h] == out[d]:
                    totals[h] += sign
        n = 2*d+7
        word = pack(raw[:n])
        for h in range(1, d+1):
            base = 2*h+5
            delta = corr(word, n, h) - corr(word >> (n-base), base, h)
            assert delta == 2*totals[h]
            pairs += 1
        row = step(row)
    return dict(depth=depth, cropped_rows=2*depth, identities=pairs)


def search(raw):
    """Find the largest passing width. The passing widths form an initial segment."""
    n = len(raw)
    w = pack(raw)

    @lru_cache(None)
    def score(h):
        # The paired tail has an odd endpoint length.
        k = n - (n-5) % 2
        lo = 2*h+5
        assert lo <= k
        twice = corr(w >> (n-k), k, h) - corr(w >> (n-lo), lo, h)
        assert twice % 2 == 0
        return twice//2

    def passes(m):
        for p in range(1, n//(8*m*m)+1):
            if all(4*m*score(j*p) <= n for j in range(1, m)):
                return p
        return None

    lo, hi = 1, math.isqrt(n//8)+1
    while hi-lo > 1:
        m = (lo+hi)//2
        if passes(m):
            lo = m
        else:
            hi = m
    p = passes(lo)
    assert p and not passes(hi)
    worst, lag = max((score(j*p), j*p) for j in range(1, lo))
    return dict(n=n, max_width=lo, first_stride=p, worst_excess=worst, lag=lag,
                slack=n-4*lo*worst, rejected_next_strides=n//(8*hi*hi))


if __name__ == '__main__':
    cases = [2**k for k in range(10, 20)] + [589824]
    word = trace(1, 0, cases[-1])
    print(json.dumps(dict(audit=audit(), widths=[search(word[:n]) for n in cases]), indent=2))
