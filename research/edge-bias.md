# Prediction at the western edge of the light cone

[Lean proof](../Thirty/EdgeBias.lean) · [Experiment](../experiments/edge_bias.py) · [Measurements](../receipts/edge_bias.json)

Let $x_t(i)$ be the single-seed row at age $t$ and $c(t)=x_t(0)$. At depth $d$, group the first $n$ rows by the $2d$ horizontal cells at sites $1-d,\ldots,d$. Write $W_v$ and $B_v$ for the numbers of rows in group $v$ with a white and a black cell respectively at the omitted site $-d$. Set

$$M(d,n)=\sum_v |W_v-B_v|.$$

This uses only the actual seed. A predictor that sees the group and guesses the omitted bit optimally wins $M(d,n)$ more times than it loses. The number of mistakes is $(n-M(d,n))/2$.

## Why this works

In one group, information from the two ends moves inwards at most one site per tick. Thus the next $d$ centre readings agree. On the western boundary of this shrinking interval the update is the previous western bit XOR a known bit. Consequently the reading at offset $d$ differs between two rows if and only if the omitted bits differed. This is the standard left-permutivity mechanism, here applied to the empirical distribution of horizontal windows.

The same majority advantage is therefore optimal for guessing $c(t+d)$ given the group. Every strategy based on the preceding $d$ centre readings, even with abstentions, is among the strategies available to this predictor. The endpoint-corrected advantage $M(d,n)+2d$ is nondecreasing in $d$. Indeed, a deeper group determines a shallower group after advancing by the difference of the depths. Shifting a sum of signs by $r$ ticks costs at most $2r$.

## Finite consequences

* An eventual period $p$ from $T$ implies $M(d,n)\ge n-2T$ for every $d\ge p$. The predictor copies the reading $p$ ticks earlier.
* One group containing both omitted bits implies $T+p>d$ for any eventual period. Otherwise the two rows share the reading at offset $d-p$ after the onset, forcing their next readings to agree. Thus even one such pair at unbounded depths would prove Problem 1. No restriction on the starting ages or their congruence classes is needed.
* For any word $u$ of length $k\le d+1$, let $A(u,n)$ count occurrences starting at $0\le t<n$, including those extending beyond $n$. Then

$$|2^k A(u,n)-n|\le (2^k-1)(M(d,n)+2d).$$

To see this, bet on the last bit only when the preceding $k-1$ bits match the prefix $v$ of $u$. Either sign of this bet is allowed. Moving back by $d-k+1$ places gives $|2A(u,n)-A(v,n)|\le M(d,n)+2(d-k+1)$. Induct on word length. For $k=1$ the result bounds the official discrepancy by $M(d,n)+2d$.

## What remains open

The Lean hypothesis `SmallAdvantage` asks that for every accuracy $a>0$ and depth floor $p$, all sufficiently large $n$ admit a $d\ge p$ with $a(M(d,n)+2d)\le n$. By monotonicity one can take $d=p$. This would imply every fixed word has frequency $2^{-k}$, hence both Problems 1 and 2. Even the weaker pair condition at unbounded depths remains unproved.

Run `python3 experiments/edge_bias.py`. The Python computation checks its first 256 strips against a separate set update and checks each reported pair against the actual temporal words. Among the first 131072 rows at depth four, the optimal horizontal advantage is 4706, the optimal advantage from four prior centre bits is 1208, and the absolute centre discrepancy is 138. The horizontal advantage rises to 123098 at depth ten. A large depth with too few samples gives a weak bound.

At depth 15 the rows aged 91000 and 125228 agree on sites −14 through 15 and differ at site −15. The search found no such pair at depths 16 through 21 among starts in the second half of this sample. These finite measurements are outside the Lean proof.
