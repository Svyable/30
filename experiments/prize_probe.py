#!/usr/bin/env python3
"""Finite Rule 30 prize probes. Not a proof of any infinite prize statement."""
import argparse
import json

def packed_trace(n):
    row = 1
    bits = 0
    for t in range(n):
        bits |= ((row >> t) & 1) << t
        row = (row << 2) ^ ((row << 1) | row)
    return bits

def scalar_trace(n):
    # Independent reference, using actual integer positions and Boolean rule.
    row = {0}
    bits = 0
    for t in range(n):
        bits |= int(0 in row) << t
        row = {x for x in range(-t-1, t+2)
               if (x-1 in row) != ((x in row) or (x+1 in row))}
    return bits

def study(n, pmax):
    reference_n = min(n, 512)
    trace = packed_trace(n)
    assert trace & ((1 << reference_n)-1) == scalar_trace(reference_n)
    rows = []
    t = 1
    while (2*t + pmax) <= n:
        mask = (1 << t)-1
        counts = [(((trace ^ (trace >> p)) >> t) & mask).bit_count()
                  for p in range(1, pmax+1)]
        prefix_black = (trace & ((1 << (2*t))-1)).bit_count()
        rows.append({"start": t, "length": t,
                     "periods_tested": pmax, "min_mismatch": min(counts),
                     "argmin_period": counts.index(min(counts))+1,
                     "zero_mismatch_periods": [p+1 for p,c in enumerate(counts) if c==0],
                     "signed_prefix_discrepancy": 2*prefix_black-2*t})
        t *= 2
    return {"trace_length": n, "period_max": pmax,
            "independent_scalar_prefix": reference_n,
            "dyadic_blocks": rows,
            "meaning": "Finite exact mismatch counts; not a proof of arbitrarily late mismatches or asymptotic balance."}

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=32768)
    ap.add_argument("--period-max", type=int, default=512)
    args=ap.parse_args()
    if args.n < 4 or not 1 <= args.period_max <= args.n-2:
        ap.error("require n >=4 and 1 <= period-max <= n-2")
    print(json.dumps(study(args.n,args.period_max),indent=2))
