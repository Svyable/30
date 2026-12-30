# How far is the centre from every short period?

**At least 255,903 changes** are needed to turn the first 589,824 centre
bits into a repeating word of any period from 1 through 4,096. This is a
lower bound of 43.38%. The word and phase can be chosen after seeing the
whole prefix. If a proposed fit ignores the first T bits, at most T can
be deducted from the lower bound.

The [finite theorem](../Thirty/Spectrum.lean) and
[general inequality](../Thirty/Repair.lean) are Lean proofs. A separate
[numerical search](../experiments/spectrum.py) gives a higher minimum of
274,544 changes, attained at period 3,970. The optimum is a computational
observation. No finite prefix settles eventual periodicity.

## The exact correlation range

Put $z_i=1-2c(i)$ for the single black seed, with time starting at zero.
For $1\le h<N$ use the ordinary signed correlation on the overlap,
with no wraparound and no division by its length.

$$
R_N(h)=\sum_{i=0}^{N-h-1}z_i z_{i+h}.
$$

For $N=589824$, Lean proves

$$
-3365\le R_N(h)\le 3112,\qquad
R_N(105545)=-3365,\qquad R_N(7766)=3112.
$$

Equivalently the number of mismatches at lag $h$ is
$(N-h-R_N(h))/2$. This checks every positive lag, including the ones
with only a few positions of overlap.

## Why even the best period table makes mistakes

For a positive period $p$, fold the signs into $p$ columns, writing
$F_r=\sum_{i<N,\ i\equiv r\pmod p} z_i$. Squaring and collecting pairs gives

$$
\sum_{r=0}^{p-1} F_r^2 = N+2\sum_{1\le j p<N} R_N(jp).
$$

The proof of [Repair.energy](../Thirty/Repair.lean) adds one observation at
a time. The new ending pairs have precisely the positive lags divisible by $p$.
Against any table of signs $w_r$, with $E$ errors, the score
$N-2E=\sum_r w_r F_r$ therefore satisfies

$$
(N-2E)^2 \le p\left(N+2\sum_{1\le jp<N} R_N(jp)\right)
\le N(p+2C)
$$

whenever $C\ge0$ is an upper bound on every positive-lag correlation.
The first inequality is Cauchy–Schwarz. The second uses at most $N/p$
summands. Substituting $C=3112$ and $p\le4096$ gives the headline.
For a tail fit, extend its proposed period back to time zero with the
same phase. At most T additional errors are introduced.

## A single open estimate for the first two prizes

The uniform cap is convenient for finite certificates. [Cancellation.lean](../Thirty/Cancellation.lean)
uses only the sum of positive parts

$$
B(N)=N+2\sum_{1\le h<N}\max(0,R_N(h)).
$$

Every table satisfies $(N-2E)^2\le p B(N)$. An eventual period would have
a table with bounded errors. Thus $\liminf B(N)/N^2=0$ suffices for Problem 1.
If $B(N)=o(N^2)$, every fixed-period table has error fraction tending to
one-half, uniformly over all tables of that period. The all-white table
gives Problem 2. Both hypotheses remain open. Even systematic exceptional
lags are compatible with this test if their total positive contribution is
subquadratic. The [kernel-certified value](diagonal-test.md) $B(589824)=242407408$ is one data point.

## How the integer certificate works

The [radix proof](../Thirty/Radix.lean) evaluates the sign polynomial and
its reversal at $b=2^{22}$. In the product the formal coefficient at
position $N-1-h$ is $R_N(h)$. To test the upper bound $C$, add
$2^{21}-1-C$ to each of the low $N-1$ coefficients. For the sizes used
here each shifted digit lies in $[0,b)$, so no carries cross a digit
boundary. Its top bit is set exactly when the coefficient exceeds $C$.
Negating the product does the lower test. A second pair of tests with
thresholds reduced by one checks the attaining lags. [LagCheck.lean](../Thirty/LagCheck.lean)
uses kernel reduction on the verified trace from the checkpoint sweep.
The block evaluation uses the numeral-passing idiom in PrizeKit's GateCover.

Run `bash scripts/verify.sh` for the proof and
`python3 experiments/spectrum.py` for the separate [measurements](../receipts/spectrum.json).
The latter uses NumPy and a whole-row recurrence. It also compares the
Fourier calculation with direct dot products at selected lags and checks
the folding identity against exact integer sums for all 4,096 periods.
