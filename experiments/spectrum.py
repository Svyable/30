"""Independent numerical diagnostics for Thirty.Spectrum. Requires NumPy."""
from pathlib import Path
import argparse
import json
import numpy as np

N = 589824
P = 4096


def orbit(n):
    # Whole row, low bit at the east edge. The Lean sweep uses two cones.
    x = 1
    for t in range(n):
        yield (x >> t) & 1
        x ^= (x << 1) | (x << 2)


def analyse(bits):
    assert len(bits) == N and np.isin(bits, [0, 1]).all()
    assert np.array_equal(bits[:1024], np.fromiter(orbit(1024), dtype=np.int8))
    z = 1 - 2 * bits.astype(np.int32)
    # This transform is a diagnostic only. Lean uses exact integer arithmetic.
    c = np.fft.irfft(abs(np.fft.rfft(z, 2*N))**2)[:N]
    assert np.max(abs(c - np.rint(c))) < 1e-4
    r = np.rint(c).astype(np.int64)
    assert r[0] == N
    high, low = int(r[1:].argmax()+1), int(r[1:].argmin()+1)
    for d in [high, low, 1, 2, P, N-1]:
        assert r[d] == z[:-d] @ z[d:]
    # Independent integer count. The best table chooses each residue by majority.
    best = (N, None)
    for p in range(1, P+1):
        q, rem = divmod(N, p)
        f = z[:q*p].reshape(q, p).sum(axis=0)
        f[:rem] += z[q*p:]
        assert f @ f == N + 2*r[p::p].sum()
        errors = int((N - abs(f).sum()) // 2)
        assert (N-2*errors)**2 <= N*(p+2*int(r[high]))
        best = min(best, (errors, p))
    assert best[0] >= 255903
    return dict(length=N, black=int(bits.sum()), high=dict(lag=high, value=int(r[high])),
                low=dict(lag=low, value=int(r[low])), positive_sum=int(r[1:].clip(min=0).sum()),
                budget=int(N + 2*r[1:].clip(min=0).sum()), periods_checked=P,
                best_errors=best[0], best_period=best[1])


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--trace', type=Path, help='optional one byte per bit, in time order')
    args = parser.parse_args()
    bits = np.fromfile(args.trace, np.uint8, count=N) if args.trace else np.fromiter(orbit(N), dtype=np.uint8)
    print(json.dumps(analyse(bits), indent=2))
