#!/usr/bin/env python3
"""Emit untrusted guesses for Lean's kernel. Run from the project root."""
from pathlib import Path
import argparse


def numeral(x):
    """Balanced expression to avoid quadratic parsing of huge numerals."""
    if x.bit_length() <= 4096:
        return f'{x:#x}'
    h = x.bit_length() // 2
    return f'(({numeral(x>>h)} <<< {h}) ||| {numeral(x % (1<<h))})'


def generate(n, block, dest):
    if n <= 0 or block <= 0 or n % (2 * block):
        raise ValueError("positive n must be divisible by twice the block size")
    x = 1
    rows = [x]
    bits = bytearray()
    for t in range(n):
        a = min(t, n-t)
        bits.append((x >> a) & 1)
        if t < n//2:
            x = (x << 2) ^ (x | (x << 1))
        else:
            x ^= (x | (x >> 1)) >> 1
        if (t+1) % block == 0:
            x &= (1 << (2 * min(t+1, n-t-1) + 1)) - 1
            rows.append(x)
    s = int(''.join(map(str, bits)), 2)
    groups = [[] for _ in range(8)]
    with dest.open('w') as out:
        print('''module
public import Thirty.Scan
@[expose] public section
namespace Thirty.Checkpoints
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0''', file=out)
        print(f'def traceBits : Nat := {numeral(s)}', file=out)
        print('def row0 : Nat := 1', file=out)
        for j, x in enumerate(rows[1:], 1):
            t = (j - 1) * block
            grow = 'true' if t < n//2 else 'false'
            print(f'def row{j} : Nat := {numeral(x)}', file=out)
            groups[(j-1) % len(groups)].append(f'theorem check{j} : scan {grow} {block} {min(t, n-t)} row{j-1} 0 = '
                  f'(row{j}, slice traceBits {n-t-block} {block}) := by decide +kernel')
        print('end Thirty.Checkpoints', file=out)
    for i, group in enumerate(groups):
        with dest.with_name(f'Part{i}.lean').open('w') as part:
            print("""module
public import Thirty.Checkpoints
@[expose] public section
namespace Thirty.Checkpoints
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0""", file=part)
            print(*group, sep="\n", file=part)
            print("end Thirty.Checkpoints", file=part)
    for width in range(1, n+1):
        position = bits[:-1].rfind(bits[-width:])
        if position < 0:
            break
    print(f'{n} bits, first unique suffix length {width}, '
          f'bound {n-width+1}, preceding occurrence of shorter suffix at '
          f'{bits[:-1].rfind(bits[-width+1:])}', flush=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--n', type=int, default=589824)
    p.add_argument('--block', type=int, default=2048)
    args = p.parse_args()
    generate(args.n, args.block, Path('Thirty/Checkpoints.lean'))
    with Path("Thirty/Stitch.lean").open("w") as f:
        print("module", file=f)
        for i in range(8):
            print(f"public import Thirty.Part{i}", file=f)
        print("""public import Thirty.Cone
@[expose] public section
namespace Thirty.Checkpoints
set_option Elab.async false""", file=f)
        print(f'theorem cut0 : Prefix traceBits {args.n} 0 0 row0 := beginSweep _ _',file=f)
        for j in range(1, args.n//args.block+1):
            t = j*args.block
            mode = 'true' if t <= args.n//2 else 'false'
            print(f'theorem cut{j} : Prefix traceBits {args.n} {t} {min(t,args.n-t)} row{j} := '
                  f'extend cut{j-1} {mode} {args.block} row{j} (by decide) (by decide) check{j}', file=f)
        print(f'theorem swept : Prefix traceBits {args.n} {args.n} 0 row{j} := cut{j}',file=f)
        print("end Thirty.Checkpoints",file=f)
