#!/usr/bin/env python3
"""Independent whole-row diagnostics. These observations have finite scope."""
import json
import hashlib
from prize_probe import packed_trace, scalar_trace


def aligned(trace, k, n, length):
    m = (4*k)**2
    b = n//(4*k*m)
    # First multiple of k in each band. Test these particular offsets only.
    offsets = [((i*b+k-1)//k)*k for i in range(m)]
    assert all(i*b <= x < (i+1)*b and x%k == 0 for i, x in enumerate(offsets))
    assert offsets[-1]+n <= length
    # Count disagreements across all unordered pairs in parallel by time.
    windows = [(trace >> s) & ((1 << n)-1) for s in offsets]
    digits = []
    for window in windows:
        for i, bit in enumerate(digits):
            digits[i], window = bit ^ window, bit & window
        if window:
            digits.append(window)
    ones = sum(d.bit_count() << j for j, d in enumerate(digits))
    squares = sum((d & e).bit_count() << (j+l)
                  for j, d in enumerate(digits) for l, e in enumerate(digits))
    total = m * ones - squares
    if m <= 64:
        assert total == sum((x ^ y).bit_count() for i,x in enumerate(windows) for y in windows[:i])
    bound = m*(m-3)*n//4
    return dict(k=k, n=n, windows=m, width=b, mismatches=total, threshold=bound,
                passes=total >= bound, discrepancy=2*(trace & ((1<<n)-1)).bit_count()-n)


def report(trace, length):
    bits = bytes(map(int, bin(trace)[2:].zfill(length)[::-1]))
    assert trace % 2**512 == scalar_trace(512)
    end = bits[-20:]
    assert bits.find(end) == length-20
    assert bits[195247:195266] == end[1:]
    missing = {}
    for k in (14, 15):
        m = 2**k
        missing[k] = [j for j in range(m)
                      if len(set(bits[j+(m if j < m//2 else 0)::m])) == 1]
    assert missing == {14: [], 15: [31589]}
    return dict(scope="Finite single-seed diagnostics. No conclusion about convergence.",
                length=length, sha256_one_byte_per_bit=hashlib.sha256(bits).hexdigest(),
                last_twenty=''.join(map(str,end)), first_shorter_occurrence=bits.find(end[1:]),
                black=bits.count(1), signed_discrepancy=2*bits.count(1)-length,
                rays_missing_flip=missing,
                aligned=[aligned(trace,k,n,length) for n in (32768,262144,393216)
                         for k in range(1, 9) if n >= 64*k**4])


if __name__ == '__main__':
    length = 1 << 19
    print(json.dumps(report(packed_trace(length), length), indent=2))
