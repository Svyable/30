# A logarithmic saving from run erosion

For every prefix of the single-seed centre, [`Loss.logarithmic`](../Thirty/Loss.lean)
proves

$$
B(N)+5N\max(0,\lfloor\log_2 N\rfloor-5)\le N^2
$$

for $N>0$, with $B(0)=0$. This excludes a strip of width
$\Omega(N\log N)$ below the trivial upper bound. The upper bound divided
by $N^2$ still tends to one. The target for [cancellation](spectrum.md)
requires the actual ratio to tend to zero.

## The contribution from the dynamics

The kit's [`Rule30WhiteCountGrowth.both_colors`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30WhiteCountGrowth.lean)
uses black-run erosion and the [black-time bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30BlackTimeGrowth.lean)
to lower-bound both colour counts. For $N\ge5$ each is at least $k=j+1$
whenever $20\cdot 8^j\le5^j(N+19)$. The black-time argument controls the
distance to the next black cell east of the centre after each black
centre tick. A large gap forces the preceding gap to have been small
and the preceding return to have been quick.

For $24k\le N$, [`Loss.erosion`](../Thirty/Loss.lean) yields

$$
B(N)\le (N-2k)^2+2k^2.
$$

To get the base-two statement when $\lfloor\log_2 N\rfloor\ge5$, write
$\lfloor\log_2 N\rfloor=5+3q+r$ with $0\le r<3$. Take $j=4q+r$.
The scale condition uses $(8/5)^4\le2^3$ and $8/5\le2$. The size
condition follows by induction. Thus the saving $4Nk-6k^2$ is at least
$15Nk/4\ge5N(3q+r)$.

## Why the coefficient approaches four

Let $m$ be the smaller colour count. The ordinary signed sum, before
clipping negative correlations, is exactly $(N-2m)^2$ by the
[folding identity](../Thirty/Repair.lean) at period one. For a lag $h$,
let $d=N-h$ and write $M_h$ for the number of unequal pairs, so
$R_N(h)=d-2M_h$.

* In general each unequal pair spends one minority occurrence, used at
  most once on each side. Hence $M_h\le2m$. When $d\le h$ the two
  intervals are disjoint and $M_h\le m$.
* If $8m\le N$ and $d>h$, then $d>N/2\ge4m$, so $R_N(h)\ge0$.
  At all lags the negative part is consequently bounded by
  $\max(0,\min(d,2m-d))$. The area of this discrete triangle is $m^2$.
  Clipping can therefore add at most $2m^2$ to the signed sum.
* If $k\le m\le3k$ and $24k\le N$, the sparse estimate applies and
  $(N-2m)^2+2m^2\le(N-2k)^2+2k^2$. For $m>3k$ use the number of
  same-colour ordered pairs, $m^2+(N-m)^2$, as an upper bound.
  It gives the same conclusion.

For a general binary word the sparse bound is sharp. Put all $m$ minority
symbols first, followed by the other colour. When $8m\le N$, each
overlap with $d\le2m$ has $M_h=\min(d,m)$, attaining the whole triangle.
This example concerns the counting inequality alone.

## What the count estimate cannot force

A binary sequence with black ticks exactly at $\lfloor(8/5)^i\rfloor$
for $i=0,1,\ldots$ already has logarithmically many of both colours.
Its signed discrepancy divided by $N$ tends to one. Since the budget
dominates squared discrepancy, its normalized budget tends to one too.
This illustrative sequence is outside the Rule 30 orbit. An argument
using only a logarithmic lower bound on the two counts cannot prove
cancellation. A proof must exploit additional structure.
