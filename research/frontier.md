# What the single seed forces

These are partial results for Stephen Wolfram's three [Rule 30 prizes](https://rule30prize.org/). All three prize problems remain open here. Times and positions start at zero. The initial black cell is at the origin. All results refer to the [pinned kit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/7d3db02c24801be01b618a0d6514f565cda2dee4).

## 1. The best possible exclusion from one prefix

Write c(t) for the centre at time t. A prefix of length N fits a pair (T,P) if P is positive and c(t+P) = c(t) whenever t ≥ T and t+P < N. The bound concerns **every** such pair. It allows an arbitrary initial transient, and P need not be minimal.

For N = 589824 the minimum of T+P is **589805**. The final 20 bits are `10100100001110000100`. If T+P ≤ 589804, shifting those 20 bits back by P would give an earlier occurrence. In fact the 20-bit word is unique in the prefix. The final 19 bits *do* occur starting at 352282. Taking T = 352282 and P = 237523 fits every available comparison and attains the bound. This witness makes no prediction beyond the prefix.

The same sweep also verifies the exact minimum 524269 at N = 524288, attained by T = 195247 and P = 329022.

The [kit window](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30FactorWindow.lean) gives 16359. Jacob Dyer and collaborators' [R30-20261125-8d0638](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-8d0638) reports 131055 with a staged kernel computation. We follow their terminal-word approach. We cut the row down to the intersection of two cones and handle all lags simultaneously.

* [Scan](../Thirty/Scan.lean) and [Cone](../Thirty/Cone.lean) keep positions −a through a, where a = min(t,N−t) at block boundaries. In the first half, a grows by one each tick and the blank exterior is known from the initial seed. In the second half, a decreases by one. The surviving cells need only the previous interior. The centre bit is read before stepping. The newest time becomes the lowest bit of the accumulated trace.
* The [generator](../scripts/checkpoints.py) proposes rows and bit slices. Each of the 288 checks runs 2048 steps with `decide +kernel`. Each endpoint becomes the next initial row. The generator supplies no postulate. The stitched theorem is `Thirty.Checkpoints.swept`.
* [Suffix](../Thirty/Suffix.lean) compares one terminal bit at a time with the word of all its predecessors, indexed by lag. OR across offsets records whether **any** discrepancy occurred. [Optimal](../Thirty/Optimal.lean) checks the resulting coverage mask and the attaining witness. The public theorem `Thirty.transient_add_period_ge` has the official centre and a hypothesis quantified over the infinite tail.

A longer finite computation alone cannot prove Problem 1. The following are attempts to find a structural contradiction.

### Horizontal words

The [return-front argument](return-front.md) gives the stronger asymptotic coefficients 7/6 for all widths and 17/14 at arbitrarily large widths. The earlier bound below includes a different width range.

Let H(w) count distinct words at positions 0, −1, …, −w over **all** ages. For every sufficiently large m, some w in [540m,900m] satisfies **60 H(w) ≥ 71 w**. This improves the cofinal coefficient 85/72 in Katip Kurtuluş's [variable-band argument](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30VariableBands.lean) by 1/360.

[Propagation](../Thirty/Propagation.lean) uses different widths to obtain a solid black interval and to date it. If both widths are deficient, recurrent words at 540m force a late black interval. Its 60m+1 predecessor snapshots, counted at width 600m, must collide with an early catalogue. Transporting the interval back to this catalogue puts its age between 540m and 760m. At successive scales the intervals overlap enough to force that same age. Keeping it fixed up to scale ⌊3m/2⌋ contradicts the lower age bound. This gives a linear lower bound at cofinal widths. Known conditional upper bounds under periodicity still allow exponential growth.

### Period two

[GateDrift](gates-and-time.md) adds a one-sided estimate at 7/29 for the black eastern samples during a hypothetical alternating tail.

[Width](../Thirty/Width.lean) turns the [seed-synchronized experiment](period-two-width.md) into a theorem for any prescribed wall. At age T an out-of-cone forced black cell at depth d > T certifies a centre mismatch by offset d. To exclude period two, overshoots at arbitrarily late black starts suffice. A fixed upper bound on d−T is unnecessary. For arbitrary p, the analogous test replays the observed p-bit word at each start. The cofinal overshoot hypotheses remain open.

[Kicks](../Thirty/Kicks.lean) constrains the eastern neighbour under hypothetical period two from time T. Set m(t) = c(t) OR cell(t,1). Let D count discrepancies m(t) ≠ m(t+2) on [T,T+2n). With integer division, Lean gives

```text
2n + floor(log₂(1 + floor(2n/(T+11)))) ≤ 5D + 7
2D + floor(log₂(1 + floor(2n/(T+5)))) ≤ 2n + 1
```

The fraction D/(2n) is thus confined asymptotically to [1/5,1/2]. The logarithmic terms give unbounded additive separation in counts. The sharpness examples for the finite tradeoff allow unrestricted left halves. They do not show either density is attained on the single seed.

## 2. An exact balance test and a joint route to the first two prizes

[Balance](../Thirty/Balance.lean) uses the kit's integer sums in `Rule30SourceEnergy`. Fix a positive integer k. Put m = (4k)² and b = ⌊n/(4km)⌋. Choose one offset xᵢ in each band [ib,(i+1)b), for 0 ≤ i < m. Let A be the sum of Hamming distances over the unordered pairs of length-n windows beginning at those offsets.

**Problem 2 holds if and only if**, for each k and all sufficiently large n, a choice exists with 4A ≥ m(m−3)n. In fact an equivalent greedy extension criterion works for every earlier partial choice. The forward implication averages over offsets using the cancellation of long prefix sums. Conversely, record the sum of the m signs at each position in the windows. Its total squared value is m²n−4A. The certificate caps this by 3mn. Bounding the two ends lost to shifting gives k |2 blackCount(n) − n| ≤ n.

**Additional alignment.** If every offset is divisible by p and the centre repeats with period p from T, then every vote after T is unanimous. Consequently m(n−T) ≤ 3n. For each p, successful aligned tests at arbitrarily large n for even one fixed k exclude that period. Requiring alignment at p = k for each accuracy k and all sufficiently large n would prove **both** Problems 1 and 2. The existence of these aligned choices is an additional open hypothesis. Balance alone allows an alternating sequence.

[Phase](../Thirty/Phase.lean) connects this same hypothesis to computation time. Suppose n = 2ad for positive a and d. One successful test with m > 6d and shifts divisible by d forces both colours in **every** residue modulo d on [n/2,2n). Indeed, a monochromatic class would force a unanimous vote at a positions, at a cost of at least a m², above the 3mn ceiling. Under the joint hypothesis take k = d for each d. Arbitrarily late intervals then exhibit both colours in every class. Taking d to be any power of two removes the cap in the bit-length bound below. That conclusion is conditional and logarithmic.

[Averaging over strides](mean.md) removes the need to control any prescribed stride. A zero lower limit of the normalized energy sum would settle Problem 1. A zero limit would settle Problems 1 and 2. Both hypotheses remain open.

The [factorial reduction](factorial.md) now allows just one test per sufficiently large factorial and a larger energy budget. The [fixed-shift reduction](quartic.md) needs only one prescribed length and one prescribed selection per scale. It uses interpolation to pass from those lengths to the full balance claim.

The [numerical report](../receipts/frontier.json) uses the first multiple of k in each band. All 20 tested cases pass. In the largest, n = 393216 and k = 8, the total is 102975838642 against a minimum of 102777225216. These are Python diagnostics, separate from the Lean implications.

## 3. A lower bound applying to infinitely many inputs

Use the kit's deterministic one-tape machine reading binary digits least significant first. [Rays](../Thirty/Rays.lean) proves the prefix locality principle directly and [Residue](../Thirty/Residue.lean) uses the same swept trace. Two inputs with at least k digits and the same k low bits have identical initial tapes wherever the head can read in k steps. If their answers differ, no input in that class with at least k digits can halt in k steps.

At k = 15 the first prefix showing both colours in **every** eligible class has length **588646**. By 524288 observations all classes except 31589 already have both colours. In that last class the first 17 terms are black, then input 588645 is white. This proves both sufficiency and minimality of the observation count for this particular test.

For every n ≥ 1, a correct machine needs at least **min(⌊log₂ n⌋ + 2, 16)** steps. In particular every n ≥ 16384 requires at least 16 steps with no exceptions. For shorter inputs the witnesses in the 15-bit classes also agree on the required shorter prefixes.

### Bounds on blocks of consecutive inputs

[Cost](../Thirty/Cost.lean) uses partially covered residue families as well. These bounds hold unconditionally for **every** interval with the indicated length and minimum start B.

| Step threshold | Interval length | Minimum B | Inputs needing at least this many steps |
|---|---:|---:|---:|
| 17 | 65,536 | 32,768 | ≥ 65,186 |
| 18 | 131,072 | 65,536 | ≥ 114,850 |
| 19 | 262,144 | 131,072 | ≥ 98,191 |

Each residue at depth k with a witnessed disagreement forces at least k+1 steps on all eligible inputs in that class. A bit mask records disagreements between the newest representative and each older eligible representative. Lean checks a byte-count table, proves the count correct by splitting a bit vector in half, and shows that rotating the interval does not change this lower bound.

Every block of 262,144 inputs starting at B ≥ 131,072 therefore needs at least **4,782,939 total steps**, averaging more than 18.24 per input. Start with 16 steps per input. Add one for each input forced to reach step 17 in each of four consecutive quarters, step 18 in each half, and step 19 in the full block. The result remains a constant lower bound on the average.

This extends the residue method in `Rule30Problem3Bounds` and G.P.J.W. Quint and Gemini's [window verification through k = 10](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261031-781b70). The bound is capped at a constant. It leaves open the existence of a sublinear algorithm.

The [exact machine construction](gates-and-time.md) also characterizes every fixed budget and relates the absence of dyadic periods to a hard input at every bit length.

## Replay

Run `bash scripts/verify.sh structural` for the general arguments alone, or `bash scripts/verify.sh` for the complete calculation. Both require Git, Python 3, and the Lean 4.35.0 binaries on PATH. The script clones the exact kit revision into the ignored build directory. Set `RULE30_KIT` to an absolute path to reuse a clean pinned checkout. Generated files are intentionally excluded from Git. The full calculation is CPU and memory intensive. Both paths audit the stated declarations and use `leanchecker --fresh` for a second kernel pass from an empty environment. This is a separate run of Lean's kernel. Official prize review and independent third-party verification are separate.

Reproduce the numerical checks with `python3 experiments/frontier.py` and `python3 experiments/period_two_width.py --tmax 4096 --slack 32`. The whole-row implementation also checks its first 512 steps against a position-set implementation.
