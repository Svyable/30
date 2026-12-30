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
    assert bits[352282:352301] == end[1:]
    assert bits[31589:588646:32768] == b"\1"*17 + b"\0"
    missing = {}
    for k in (14, 15):
        m = 2**k
        missing[k] = [j for j in range(m)
                      if len(set(bits[j+(m if j < m//2 else 0)::m])) == 1]
    assert missing == {14: [], 15: []}
    # Independently count the classes forcing at least k+1 steps.
    steps = {}
    for k in (16, 17, 18):
        d = 2**k
        steps[k] = sum(len(set(bits[r::d])) == 2 for r in range(d//2, d//2+d))
    assert steps == {16: 65186, 17: 114850, 18: 98191}
    minimum = 16*262144 + 4*steps[16] + 2*steps[17] + steps[18]
    assert minimum == 4782939
    # Start at each class's first input with 15 or more digits.
    last_flip = max(i + 32768*bits[i::32768].index(1-bits[i])
                    for i in range(16384, 16384+32768))
    assert last_flip == 588645
    return dict(scope="Finite single-seed diagnostics. No conclusion about convergence.",
                length=length, sha256_one_byte_per_bit=hashlib.sha256(bits).hexdigest(),
                last_twenty=''.join(map(str,end)), first_shorter_occurrence=bits.find(end[1:]),
                black=bits.count(1), signed_discrepancy=2*bits.count(1)-length,
                rays_missing_flip=missing, first_complete_15bit_prefix=last_flip+1,
                classes_exceeding_step_budget=steps, time_floor_per_262144=minimum,
                aligned=[aligned(trace,k,n,length) for n in (32768,262144,393216)
                         for k in range(1, 9) if n >= 64*k**4])


if __name__ == '__main__':
    length = 589824
    print(json.dumps(report(packed_trace(length), length), indent=2))
