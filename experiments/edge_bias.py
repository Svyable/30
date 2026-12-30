#!/usr/bin/env python3
"""Integer diagnostics for Thirty.EdgeBias, using only the single seed."""

import collections
import json


def strips(count, radius):
    """Bit j of a strip denotes site j-radius. Verify 256 ages with a set."""
    full, active = 1, {0}
    mask = (1 << (2*radius + 1)) - 1
    for t in range(count):
        word = ((full >> (t-radius)) if t >= radius else (full << (radius-t))) & mask
        if t < 256:
            assert word == sum(1 << (p+radius) for p in active if abs(p) <= radius)
            active = {p for p in range(-t-1, t+2)
                      if (p-1 in active) != (p in active or p+1 in active)}
        yield word
        full = (full << 2) ^ (full | (full << 1))


def group(word, radius, d):
    assert 0 <= d <= radius
    window = word >> (radius-d)
    return (window >> 1) & ((1 << (2*d))-1), window & 1


def score(rows, bits, radius, n, d):
    skew = collections.Counter()
    prediction = collections.Counter()
    for t in range(n):
        key, tip = group(rows[t], radius, d)
        skew[key] += 1 - 2*tip
        prediction[int.from_bytes(bits[t:t+d], 'little')] += 1 - 2*bits[t+d]
    m = sum(map(abs, skew.values()))
    best = sum(map(abs, prediction.values()))
    discrepancy = abs(2*sum(bits[:n])-n)
    assert discrepancy <= m + 2*d and best <= m
    return dict(n=n, depth=d, groups=len(skew), advantage=m,
                temporal_advantage=best, discrepancy=discrepancy,
                certified_k=n//(m+2*d) if m+2*d else None)


def twins(rows, bits, radius, n, d):
    seen = {}
    for t in range(n//2, n):
        key, tip = group(rows[t], radius, d)
        if (key, 1-tip) in seen:
            s = seen[key, 1-tip]
            assert bits[s:s+d] == bits[t:t+d] and bits[s+d] != bits[t+d]
            return dict(depth=d, s=s, t=t, context=key)
        seen[key, tip] = t
    return None


def report():
    radius, limit = 21, 1 << 17
    rows = list(strips(limit+radius, radius))
    bits = bytes((word >> radius) & 1 for word in rows)
    scales = [1 << j for j in range(8, 18)]
    checkpoints = [score(rows, bits, radius, n, (n.bit_length()-1)//4) for n in scales]
    depth_scan = [score(rows, bits, radius, limit, d) for d in range(1, 11)]
    late = [twins(rows, bits, radius, limit, d) for d in range(1, radius+1)]
    return dict(scope='Finite single-seed measurements. No tail estimate is assumed.',
                scalar_prefix=256, checkpoints=checkpoints, depth_scan=depth_scan,
                late_twins=[row for row in late if row],
                no_late_twin=[d for d, row in enumerate(late, start=1) if row is None])


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
