#!/usr/bin/env python3
"""Seed-specific CQ01 width test, not a proof of the Rule 30 prize.

The official kit's sideways uniqueness forces a single left row under the
alternating center. Recover its initial left bits by time-column inversion.
For an actual seed row at time T the left support is contained in depth T.
A nonzero forced bit beyond T rules out an alternating tail starting there.
"""
import json
import argparse

def left_bits(center, right_one, horizon):
    out = 0
    cur, nxt = center, right_one
    for d in range(1, horizon+1):
        mask = (1 << (horizon+1-d))-1
        prev = ((cur >> 1) ^ (cur | nxt)) & mask
        out |= (prev & 1) << (d-1)
        cur, nxt = prev, cur
    return out

def forced_right_trace(r, horizon):
    trace = 0
    for t in range(horizon+1):
        trace |= (r & 1) << t
        r = (r << 1) ^ (r | (r >> 1)) ^ (1-t%2)
    return trace

def force_left(r, horizon):
    c = sum(1 << t for t in range(0,horizon+1,2))
    return left_bits(c, forced_right_trace(r,horizon), horizon)

def independent_control():
    # Exhaust all configurations on [-3,3]; evolve using a position set,
    # record the actual time columns, reconstruct the true left initial bits.
    n=0
    for pattern in range(128):
        initial={x-3 for x in range(7) if pattern>>x&1}
        row=set(initial)
        c,b=0,0
        for t in range(7):
            c|=int(0 in row)<<t
            b|=int(1 in row)<<t
            row={x for x in range(-4-t,5+t)
                 if (x-1 in row)!=((x in row) or (x+1 in row))}
        expect=sum(1<<(d-1) for d in range(1,7) if -d in initial)
        assert left_bits(c,b,6)==expect
        n+=1
    return n

def independent_driven_control():
    # independently check the prescribed alternating-boundary evolution.
    for pattern in range(128):
        row={p+1 for p in range(7) if pattern>>p&1}
        b=0
        for t in range(13):
            b|=int(1 in row)<<t
            wall=(t%2==0)
            row={x for x in range(1,9+t)
                 if ((wall if x==1 else x-1 in row)
                     != ((x in row) or (x+1 in row)))}
        assert forced_right_trace(pattern,12)==b
    return 128

def run(tmax, slack):
    controls=independent_control()
    driven_controls=independent_driven_control()
    row=1
    hist={}
    misses=[]
    strongest=[]
    for t in range(tmax+1):
        if (row>>t)&1:
            right=row>>(t+1)
            forced=force_left(right,t+slack)
            tail=forced>>t
            if not tail:
                misses.append(t)
            else:
                d=(tail&-tail).bit_length()-1+1
                hist[d]=hist.get(d,0)+1
                strongest.append((d,t))
        row=(row<<2)^((row<<1)|row)
    return {"horizon_t":tmax,"slack":slack,
            "independent_controls":controls,
            "independent_driven_controls":driven_controls,
            "tested_black_start_times":sum(hist.values())+len(misses),
            "unresolved_in_window":misses,
            "first_forced_black_beyond_width_histogram":hist,
            "largest_overshoots":sorted(strongest,reverse=True)[:10],
            "scope":"Finite checks only; a universal overshoot theorem remains open."}

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--tmax",type=int,default=2048)
    ap.add_argument("--slack",type=int,default=32)
    a=ap.parse_args()
    if a.tmax<0 or a.slack<1: ap.error("nonnegative tmax and positive slack required")
    print(json.dumps(run(a.tmax,a.slack),indent=2))
