#!/usr/bin/env python3
"""Finite checks of the fixed shifts i*k at lengths n=64*k^4."""
import hashlib
import json

from prize_probe import packed_trace, scalar_trace


LAST = 11
LENGTH = 64*LAST**4 + (16*LAST**2 - 1)*LAST


def check(bits, k):
    n, m = 64*k**4, 16*k**2
    assert n + (m-1)*k <= len(bits)
    energy = 0
    # Within a residue, moving t forward by k deletes and adds one sign.
    for r in range(k):
        vote = m - 2*sum(bits[r:r+m*k:k])
        energy += vote**2
        for t in range(r+k, n, k):
            vote += 2*(bits[t-k] - bits[t+(m-1)*k])
            energy += vote**2
    if k <= 4:
        direct = sum(sum(1-2*bits[t+i*k] for i in range(m))**2 for t in range(n))
        assert direct == energy
    return dict(k=k, n=n, m=m, energy=energy, threshold=3*m*n, passes=energy <= 3*m*n)


def report(bits):
    assert len(bits) == LENGTH and max(bits) <= 1
    assert sum(b << i for i, b in enumerate(bits[:512])) == scalar_trace(512)
    rows = [check(bits, k) for k in range(1, LAST+1)]
    return dict(scope="Finite single-seed tests only. Eventual success remains open.",
                length=LENGTH, sha256_one_byte_per_bit=hashlib.sha256(bits).hexdigest(),
                scalar_prefix=512, direct_energy_through_k=4,
                passed=sum(row["passes"] for row in rows), tests=rows)


if __name__ == "__main__":
    trace = packed_trace(LENGTH)
    print(json.dumps(report(bytes(map(int, bin(trace)[2:].zfill(LENGTH)[::-1]))), indent=2))
