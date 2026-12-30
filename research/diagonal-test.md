# How many lags do we need to control?

[Paired Rule 30 rows](pivot.md) · [Unconditional bound](loss.md) · [Lean equivalence](../Thirty/DiagonalTest.lean) · [Finite certificate](../Thirty/BudgetCheck.lean)

For the centre of the single black seed, let $z_t=1-2c(t)$ and write

$$
R_N(h)=\sum_{i=0}^{N-h-1}z_i z_{i+h},\qquad
B(N)=N+2\sum_{1\le h<N}\max(0,R_N(h)).
$$

**Status.** We prove two tests equivalent to $B(N)=o(N^2)$, an unconditional saving of order $N\log N$ from the trivial bound, and an exact evaluation at $N=589824$. We have not proved either asymptotic test. Both prize problems remain open here.

## The test using the actual update law

For each positive integer $m$, consider the following requirement for **every sufficiently large** $N$. Pick one positive stride $p$ with $8m^2p\le N$. The stride may depend on $N$. At each lag $h=p,2p,\ldots,(m-1)p$, perform this count.

1. Put $k=\lfloor(N-2h-5)/2\rfloor$. For each depth $d=h,\ldots,h+k-1$, take rows of ages $d+5$ and $d+6$. Remember the colour of site $-d$ in each.
2. Keep only the cells at sites $1-d,\ldots,d$ and set the rest to white. Evolve this cropped row by Rule 30. Select it when its centre readings after $d-h$ and $d$ steps agree.
3. Let $E_h(k)$ count selected rows whose remembered colour was white minus those whose remembered colour was black. Require $4m E_h(k)\le N$.

The simultaneous existence of such a stride for every fixed $m$ and all sufficiently large $N$ **is equivalent** to the desired cancellation estimate. This is [DiagonalTest.iff_tail](../Thirty/DiagonalTest.lean). Requiring a stride only at arbitrarily large $N$ for each $m$ is equivalent to a zero lower limit of $B(N)/N^2$, sufficient for nonperiodicity alone.

The key seed-specific fact is that the remembered colours of the two rows are always opposite. Applying Rule 30 along the diagonal from the removed site gives the [exact pairing identity](pivot.md)

$$
R_{2h+5+2k}(h)=R_{2h+5}(h)+2E_h(k).
$$

Thus $|R_N(h)-2E_h(k)|\le h+6$. Under the stride restriction and $N\ge48m$, the endpoint error multiplied by $4m$ is at most $N$. This proves that passing the count test implies $mR_N(jp)\le N$ for every $0<j<m$. In the other direction, a progression passing the correlation test below at width $8m^2$ passes the count test at width $m$.

## Why one progression controls the entire budget

Call a positive stride good at width $m$ when $mp\le N$ and $mR_N(jp)\le N$ for $0<j<m$. There is no lower bound on the correlations. [Progression.transfer](../Thirty/Progression.lean) gives

$$
m B(N)^2 \le 18 N^4.
$$

In particular, width $18a^2$ gives $aB(N)\le N^2$. Here is the proof.

* Let $x_s$ be the vector of $N$ signs starting at position $s$, extended by zeros in an interval of length $4N$. Its inner product with $x_t$ is $R_N(|s-t|)$, with the empty overlap valued at zero. Choose $s_i=N+ip$ for $0\le i<m$.
* Each row in the matrix of positive parts of their inner products has sum at most $2N$, including the diagonal. For any subset of these vectors the squared norm of their sum is at most $2mN$ by expansion.
* For each $0\le t<3N$, select just the vectors with positive inner product against $x_t$. The sum $F(t)$ of these inner products satisfies $F(t)^2\le 2mN^2$ by Cauchy–Schwarz.
* Every chosen shift lies in $[N,2N)$, so summing over $t$ counts $B(N)$ once per shift. Hence $(mB(N))^2=(\sum_t F(t))^2\le (3N)^2\cdot 2mN^2$. See [Translate.lean](../Thirty/Translate.lean).

Conversely, for $N\ge2md$ and $4dm^3 B(N)\le N^2$, [Dilate.select_stride](../Thirty/Dilate.lean) finds a good stride divisible by any prescribed $d>0$ in $(N/(2m),N/m]$. Put $K=\lfloor N/(2md)\rfloor$ and test $p=d(K+1),\ldots,d(2K)$ in steps of $d$. At any fixed positive multiplier, the tested lags are distinct. Summing their positive correlations costs at most $B(N)$. Averaging the sums over the multipliers gives at least one good stride. The loss in the required accuracy is harmless since the asymptotic hypothesis supplies every accuracy.

## What would close the proof?

A sufficient route is to show for each fixed $h>0$ that the positive part of $E_h(k)$ is $o(k)$, with no uniformity over $h$. [DiagonalTest.of_upper](../Thirty/DiagonalTest.lean) uses stride one and takes the maximum of only finitely many thresholds at a time. The pivot flip cancels the unselected baseline exactly. It does not control the imbalance after selection. A proof has to address that dependence or construct the more flexible strides directly.

## Exact finite check

[Clip.lean](../Thirty/Clip.lean) reuses the [radix product](spectrum.md) at base $b=2^{22}$. Add $b/2$ to each signed digit. Its high bit now marks a nonnegative coefficient. Expand the marked bits into masks of the lower 21 bits and remove all other bits. This leaves exactly the positive parts, including lag zero. Move odd positions down one digit and add them to the even positions. Reduction modulo $b^2-1$ sums those pairs exactly because the total is below the modulus. The kernel checks the resulting sum of **121,498,616**. Doubling it and subtracting the lag-zero term gives

$$
B(589824)=242407408,\qquad B(589824)/589824^2 < 1/1435.
$$

Adding one observation changes each old positive part by at most one. The [drift bounds](../Thirty/Envelope.lean) give $1000B(N)\le N^2$ throughout $589735\le N\le589913$ and $100B(N)\le N^2$ throughout $587102\le N\le592588$. At $589824$, Lean also proves the diagonal test succeeds for every width through 70 and every admissible stride. All these bounds concern a finite range.

Run `bash scripts/verify.sh` for the full proof. Independently, `python3 experiments/diagonals.py` checks the crop construction directly on small rows, then uses the pairing identity to [search larger widths](../receipts/diagonals.json). These integer diagnostics are outside the proof.

For a separate check after the full build, run `python3 scripts/check_cancellation.py` in the root of the repository with the same pinned kit. This asks PrizeKit's own checker to replay the eleven modules in partial-result mode. The checker validates each named theorem and its axioms. Partial mode leaves the mathematical scope of the statements to the reader.

## Restricting the test to powers of two

[Half.iff_diagonals](../Thirty/Half.lean) proves that the exact same diagonal count test is necessary and sufficient if tested only at $N=2^j$ for all sufficiently large $j$ at each fixed width. A bound at a sparse collection of unrelated lengths would not give the following interpolation.

The finite inequality is

$$
6a\le n\le N\le 2n,\qquad 1728a^3B(N)\le N^2
\quad\Longrightarrow\quad aB(n)\le n^2
$$

for positive integers $a$. The loss in accuracy does not depend on the observation length.

To see this, set $k=\lfloor n/(6a)\rfloor$, so $6ak\le n\le12ak$. Use the $k$ translates of the length-$n$ prefix at offsets $n+i$, $0\le i<k$. For each test position $t$ in $[0,3n)$, select the translates with positive inner product against the length-$n$ prefix starting at $t$. Call the sum of selected inner products $F(t)$.

Replace each selected vector by the corresponding length-$N$ vector, cropped to coordinates below $2n$. At most $i$ signs disappear from the end of the shorter vector. The total error is bounded by $k^2$. The squared norm of the sum of the uncropped longer vectors is at most $kB(N)$, since each row of positive inner products sums to at most $B(N)$. A common crop only decreases this squared norm. Cauchy–Schwarz now gives

$$
F(t)\le k^2+\sqrt{nkB(N)}\le nk/(3a).
$$

Indeed, $36a^2B(N)\le nk$ by the hypotheses. Summing over $t$ gives $kB(n)\le n^2k/a$. Applying this at the next power of two proves the transfer. It still leaves the diagonal test at unbounded dyadic horizons open.
