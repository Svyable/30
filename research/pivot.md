# Fixed-lag cancellation from paired western inputs

[Lean proof](../Thirty/Pivot.lean) · [Correlation convention](spectrum.md)

Fix a positive lag $h$. The single seed supplies pairs of rows in which one
western cell always flips. By removing that cell, we can reduce a signed
correlation to a single count difference. Whether this difference is
sublinear remains open.

## How to count

For every $d=h,h+1,\ldots$ use the rows at ages $d+5$ and $d+6$. In
each row remember the bit at site $-d$, called the pivot. Retain sites
$1-d,\ldots,d$ and set every other site to white, including the pivot.
Run Rule 30 afresh from this cropped row. Keep the row if the centre
readings at offsets $d-h$ and $d$ agree. Equivalently, the selector
$S$ given by their XOR is false.

Let $E_h(m)$ be the number of kept rows with a white original pivot
minus the number with a black original pivot, across $m$ such pairs.

The signed overlap correlation satisfies the exact identity

$$
R_{2h+5+2m}(h)=R_{2h+5}(h)+2E_h(m).
$$

For every $N\ge 2h+5$, setting $m=\lfloor(N-2h-5)/2\rfloor$ gives

$$
|R_N(h)-2E_h(m)|\le h+6.
$$

Consequently $R_N(h)=o(N)$ if and only if $E_h(m)=o(m)$.
There is also a one-sided equivalence. The positive part of $R_N(h)$
is sublinear if and only if the positive part of $E_h(m)$ is sublinear
(`upper_iff`). Large negative excesses are allowed by the latter test.

## Why it works

In Rule 30 each update is the left bit XOR the OR of the other two.
Following the pivot diagonally east for $d$ ticks, each step adds one
OR gate by XOR. The cropped evolution preserves every gate on this
path. The missing pivot cannot reach either input of a gate in time,
or the earlier centre reading. Thus the original XOR comparison is
the selector XOR the pivot (`transport`, `from_crop`).

The left diagonals at depths five and six agree at every age from
five on and both alternate. The proof checks the relevant diagonals
jointly by induction on the age, following the five/six flip of
PrizeKit's `Rule30TraceEdge.cell_neg_flip_five_six`. Hence the two
pivots in one pair have opposite signs. If $w=1$ for white and $w=-1$
for black, the individual correlation contribution is
$2w\mathbf{1}_{S=0}-w$. The two $-w$ terms cancel exactly. Each pair
accounts for the later endpoints $2d+5$ and $2d+6$. Increasing $d$
by one covers the next two endpoints with no gaps or duplication.
There are $h+5$ initial comparisons and at most one unpaired final
comparison, giving the stated error bound.

## A weaker exact test for Problem 1

Write $A_d$ and $B_d$ for the two selector bits in order. A *defect* at
depth $d$ means $A_d=B_d$ or $B_d\ne A_{d+1}$. The pivot signs flip
inside a pair and agree across the boundary to the next pair. A defect
therefore means that the original lag comparison changes at least once
among later endpoints $2d+5,2d+6,2d+7$.

If depths $l$ through $u$ are free of defects, where $l\ge h$, Lean
proves $c(t+2h)=c(t)$ whenever $2l+5\le t+h$ and $t+2h\le2u+7$
(`locked`). The XOR comparisons at $t+h$ and $t+2h$ are then equal.
Conversely an eventual period $h$ prevents all sufficiently late defects.
Thus Problem 1 holds exactly when every positive lag has defects at
arbitrarily large depths (`problem1_iff`). The existence of these
defects on the infinite single-seed orbit remains unproved.
