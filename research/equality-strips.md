# A frequency interval forbidden by eventual alternation

## Kernel-checked gap

Suppose the single-seed centre has eventual period two. A constant tail
is impossible, so from a sufficiently late white start $S$ it alternates.
Set $B=S+2j$ and count the black bits at site $+1$ on the next $n$ white
ticks, including $B$, by $K(B,n)$.

[Drift.lean](../Thirty/Drift.lean) proves that one fixed inequality
holds for **every** $j,n\ge 0$.

- $29K(B,n)+\lfloor n/332\rfloor\le 7n+53$.
- $7n+\lfloor n/332\rfloor\le 29K(B,n)+53$.

Dividing by $29n$ shows that any subsequential limit as $n$ grows
stays at least $1/(29\cdot332)$ away from $7/29$. In particular,
an exact count of 4,333 in windows of 17,951 samples at arbitrarily
late white starts would rule out period two. This last implication is
the theorem `exclude_fixed`. Its recurrence hypothesis remains open.

[EqualityGraph.lean](../Thirty/EqualityGraph.lean) rules out 329
consecutive samples of either equality pattern by lifting the observed
path through 27 layers. The checker in
[EqualityCheck.lean](../Thirty/EqualityCheck.lean) verifies the packed
data in 127 groups. It uses kernel reduction for each group.

The integer potential in [GateDrift.lean](../Thirty/GateDrift.lean)
is nondecreasing. An interval of 329 steps with no increase would
force one of the forbidden patterns. The potential at every flat step
has a fixed residue modulo four within the branch. If the gain in
332 steps were at most three, remove strict edges from the two ends.
At most three steps disappear. The remaining interval of at least 329
steps starts and ends on flat edges, so the endpoint levels are congruent
modulo four. They differ strictly, a contradiction. Summing the gains
of four per block and using the original potential bound of 215 gives
the two displayed inequalities.

## Sharper bounds from Python

The sharpened constants here come from two reproducible Python
enumerations. They have not been verified in Lean.

Suppose the Rule 30 single-seed centre eventually has period two. By
`Thirty.GateDrift`, it must then alternate. Choose a white start $S$
after the gate rank stabilizes. For $B=S+2j$, write $K(B,n)$ for the
number of black cells at site $+1$ at times $B,B+2,\ldots,B+2(n-1)$.
One of the following inequalities holds for **all** $j,n\ge0$.

- $55K(B,n)\le13n+78$.
- $25n\le103K(B,n)+190$.

Thus no limiting frequency can lie in $(13/55,25/103)$, approximately
$(0.23636,0.24272)$. This includes $7/29$. The same exclusion applies
to subsequences of growing windows with moving starts in the tail.

**One count would suffice to contradict alternation if it recurs
arbitrarily late.** At a white start with $n=527$ and $K(B,n)=126$,
the two signed discrepancies are $79$ and $197$. They exceed both
allowances. A single observed occurrence gives no contradiction
because the time of rank stabilization is unknown.

## Reproduce

From the repository root, set `RULE30_KIT` to the pinned PrizeKit
checkout. Run these commands.

```sh
python3 scripts/gate_drift.py "$RULE30_KIT"
python3 scripts/equality_strips.py --verbose
python3 scripts/gate_interval.py "$RULE30_KIT"
```

The last check reads transitions from PrizeKit and the packed labels
from `Thirty/GateDrift.lean`.

## Excluding the equality cycles

The strip width excludes the driven centre. The two masks are
read least significant bit first.

| Mask | Black phases modulo 29 | Width | Total tick loss | Forbidden sample length |
| --- | --- | ---: | ---: | ---: |
| 17369353 | 0, 3, 8, 11, 16, 19, 24 | 15 | 120 | 61 |
| 17318473 | 0, 3, 6, 9, 14, 19, 24 | 28 | 196 | 99 |

An equality interval of $n$ steps of the integer potential forces
the first neighbour to follow a rotation of the corresponding mask
for $n$ samples. Such an interval supplies $2n$ consecutive rows,
including the black-centre row immediately following the final sample.

Build a directed graph for width one. There are 58 phases in ticks,
and phase advances by one modulo 58. At an even phase $2k$ the centre
is white and the first site has the prescribed bit at phase $k$. At
odd phases the centre is black and the first site is free. Hence there
are 87 vertices. Any rotation corresponds to a possible starting phase.

In general each vertex remembers the history of its construction,
including its phase and its row through column $w$. Its label $(a,b)$
records just the rightmost two cells, at sites $w-1,w$. To add column
$w+1$, replace each vertex $i$ by the two vertices $(i,x)$ for
$x\in\{0,1\}$ with new label $(b,x)$. For each old edge $i\to j$,
write $b'$ for the second bit of the label at $j$. Keep the lifted edge
$(i,x)\to(j,y)$ exactly when

$$
b'=a\mathbin{\mathrm{xor}}(b\lor x),
\qquad
x=1\implies y=1-b.
$$

The first identity is Rule 30 at site $w$. The implication follows
from Rule 30 at $w+1$ regardless of the unseen bit farther right.
A real strip path therefore lifts to a path of the same number of
vertices. The eastern initial row and far boundary are arbitrary.

A pruning round deletes all vertices without an incoming edge or
all vertices without an outgoing edge. A path loses at most its first
vertex in the former case, at most its last vertex in the latter.
Choose the larger deletion set, breaking ties in favour of the
incoming-edge test. Between lifts, stop once at most 4096 vertices
remain or no further deletion is possible. The cap only controls the
amount of work. At the final width continue to exhaustion.

The accumulated number of
rounds bounds the loss in path length over all lifts. When the graph
is empty, a path longer than that total would have left at least one
vertex, a contradiction. In particular $2\cdot99>196$.

## Charging whole blocks

Within a fixed rank, let $s=+1$ on the low branch and $s=-1$ on
the high branch. Write $p$ for the original gate potential. For a
transition $i\to j$ emitting $b\in\{0,1\}$, its slack is

$$
p(i)-p(j)-s(116b-28)\ge0.
$$

An edge with zero slack is tight. The strip exclusions limit runs of
tight edges to at most 60 on the low branch and 98 on the high branch.
Slice any window immediately after each edge of positive slack.
Each complete block is a tight prefix followed by one edge of positive
slack. The terminal block consists entirely of tight edges and can
be empty.

Given $a/d$, assign a block of length $m$ containing $k$ black
samples the signed cost $s(dk-am)$. For every state the script
enumerates all allowable complete blocks and terminal prefixes.
It checks that every tight continuation is unique and advances the
specified phase. It then computes and verifies a second nonnegative
integer potential $q$ satisfying

$$
q(i)\ge q(j)+s(dk-am)
$$

for every complete block from $i$ to $j$. For a terminal prefix use
zero in place of $q(j)$. The computed bounds are as follows.

| Branch | $a/d$ | Inequalities | Maximum $q$ |
| --- | ---: | ---: | ---: |
| Low | $13/55$ | 1972 | 78 |
| High | $25/103$ | 4375 | 190 |

Summing over the blocks cancels the intermediate potentials and
gives the stated inequalities. This proof uses the locations and
sizes of the strict steps as well as the cap on their spacing.

## How the packed graph differs

`scripts/equality_data.py` generates the data of
`Thirty/EqualityData.lean`. It keeps up to 400 vertices at an
intermediate layer when possible, choosing which end to prune based
on how many vertices each choice removes. The final lift at each of
the two target widths prunes until no edge path can remain. Every
pruning rank is below 70. The 16,185 retained vertices have tags
70 through 16,254. Each extension is a retained vertex at the next
width, a tag below 70, or a tag from 16,255 to 16,324. The latter
two ranges represent deletions from the front and back respectively.

The checker proves that every temporal edge involving a removed
vertex goes from a smaller tag to a larger one. It checks tighter
bounds on the available tags separately at each depth. If there are
$L$ front ranks and $R$ back ranks, deleting $L$ rows from the
front and $R$ from the back leaves only retained vertices. The proof
uses the larger cost of the two templates at each depth and each end.

The cumulative costs over 27 lifts are 349 at the front and 306 at
the back. The 329 samples occupy 657 rows from the first to the last
white tick inclusive. At least the row at offset 349 survives to
width 28. The table has no retained vertex at that depth, a
contradiction. The sharper Python calculation uses a larger graph
and handles the two costs separately for each template.

The argument leaves open whether either branch is realized.
It does not prove nonperiodicity or unconditional centre balance.
