# Two Rule 30 prizes from one estimate at factorial strides

**The estimate is open.** [Factorial.lean](../Thirty/Factorial.lean) proves
the implications for the single black seed. Write z(t) = 1−2c(t) for the
signed centre bit. For k positive, use the same test statistic as the
[quartic test](quartic.md), with m = 16k² and N = 64k⁴.

$$
V_k(t)=\sum_{i=0}^{m-1}z(t+ik),\qquad
E(k)=\sum_{t=0}^{N-1}V_k(t)^2.
$$

It suffices that, **for every sufficiently large j**, at k = j!,

$$
E(k)\le 4k m N = \frac{m^2 N}{4k}.
$$

The earlier hypothesis used every sufficiently large integer k and required
E(k) ≤ 3mN. The Lean theorem `of_quartic` proves that the earlier hypothesis
implies this one. The new test makes no demand between successive factorials.
Each test costs more as k increases. Sparsity is a reduction in proof
obligations, not a claim about simulation cost.

## Why no prefix gets lost

Let D(n) be the sum of the first n signs. Restrict the sum of squares to the
first n ≤ N starts. Summing the votes there differs from m D(n) by at most
2m²k because each shifted interval loses and gains at most mk endpoints.
For any positive integer a with 64 a² k³ ≤ n the estimate implies

$$
4a^2 E(k)\le m^2 n,\qquad 4a m k\le n.
$$

Cauchy–Schwarz bounds the absolute sum of votes by mn/(2a). Dividing by m
and adding the endpoint error gives **a |D(n)| ≤ n**. Lean sums the squares
of 2aVₖ(t) ± m to obtain the same inequality without square roots.

For j ≥ 7 the elementary inequality (j−6)(j+1)³ ≤ j! holds by induction.
Consequently, for j ≥ a²+7,

$$
64a^2 ((j+1)!)^3 \le 64(j!)^4.
$$

A test at (j+1)! therefore controls the entire interval from the previous
factorial horizon through its own. For every a the intervals eventually
cover every prefix. This proves the kit's exact `Problem2` under the estimate.

## Why one passing stride splits every residue

If the centre were monochrome in one class modulo k throughout [N/2,2N),
there would be N/(2k) unanimous votes starting in that class in [N/2,N).
They contribute m²N/(2k), twice the allowed energy. Thus both colours occur
in each class, also modulo each divisor of k. Every positive integer divides
all sufficiently large factorials. An eventual period would make each of
its classes monochrome after the transient, proving the contradiction
required for `Problem1`.

Taking powers of two as the divisors also forces at least ⌊log₂ n⌋+2 steps
for every positive input n on the kit's one-tape machine. This conclusion
is conditional and logarithmic. It leaves the linear-time question open.

## Finite evidence

The [existing independent numerical run](../receipts/quartic.json) includes
the first three distinct factorial strides. The third test reads 86,394
centre bits. The next stride 24 needs 21,454,824 bits.

| k | E(k) | 4kmN |
|---:|---:|---:|
| 1 | 564 | 4,096 |
| 2 | 42,772 | 524,288 |
| 6 | 49,440,248 | 1,146,617,856 |

The kernel-checked implications make no use of this table. The central
open question is whether the actual orbit supplies the estimate beyond
all finite cutoffs. One cannot assume the votes behave like independent
coin tosses.
