# One energy estimate would settle the first two Rule 30 prizes

The [factorial test](factorial.md) weakens the hypothesis for both prizes and keeps the same statistic.

**Open hypothesis.** This is a sufficient condition. We have proved the implication in [Lean](../Thirty/Quartic.lean). The required estimate for unbounded k remains open.

Let c(t) be 1 on a black centre and 0 on a white centre in the single-seed orbit. Put z(t) = 1 − 2c(t). For each positive integer k, fix

- m = 16k² signs per sum,
- N = 64k⁴ starting times,
- shifts 0, k, 2k, …, (m−1)k.

Form the nonnegative integer

$$
E(k)=\sum_{t=0}^{N-1}\left(\sum_{i=0}^{m-1} z(t+ik)\right)^2.
$$

Call k successful if **E(k) ≤ 3mN**. All parameters are fixed. At this length the [window test](frontier.md) has width k. The unique multiple of k in the i-th band is ik.

## What would be enough?

| Claim | Sufficient hypothesis | Lean theorem in Thirty.Quartic |
|---|---|---|
| The centre is never eventually periodic | Every positive integer has arbitrarily large successful multiples | aperiodic |
| The limiting black frequency is one-half | Every sufficiently large integer is successful | balance |
| Both conclusions together | Every sufficiently large integer is successful | joint |
| At least ⌊log₂ n⌋ + 2 steps for each positive n in the kit's one-tape model | Every positive integer has arbitrarily large successful multiples | time |

The last row is logarithmic. The computational prize requires a much stronger conclusion. For the first row, the successful multiples may be arbitrarily sparse.

## Why these tests work

**Periodicity.** Suppose d divides k. If one residue class modulo k were monochrome from N/2 through 2N−1, at least N/(2k) votes would be unanimous. They contribute at least m²N/(2k), exceeding 3mN since m > 6k. Thus every class modulo k contains both colours there. The same holds modulo d. In particular, if all times after T repeated with period d, taking a successful multiple k ≥ T would give a contradiction. Applying this to powers of two also supplies indistinguishable input pairs for machines that halt before reading the whole input.

**Balance.** Write D(n) = 2 blackCount(n) − n. The [energy identity and boundary estimate](../Thirty/Balance.lean) give k |D(N)| ≤ N on each successful scale. If N ≤ n < 64(k+1)⁴, the discrepancy changes by at most n−N. The elementary inequality k(n−N) ≤ 4n gives

$$
k|D(n)|\le 5n.
$$

This controls all intervening prefixes. For any accuracy a, use k ≥ 5a. The implication actually gives a discrepancy of order at most n to the power 3/4. Balance by itself need not supply the energy estimate.

## Numerical checks

[The recorded run](../receipts/quartic.json) passes for k = 1 through 11. At k = 11 the test uses 1,936 signs at each of 937,024 starting times. The energy is 1,864,802,012 against a ceiling of 5,442,235,392. This uses 958,309 centre bits in a **separate numerical calculation**. The kernel-checked trace in [the finite bound](frontier.md) has 589,824 bits. Neither finite calculation establishes eventual success.

Run `python3 experiments/quartic.py` from the project root. The code uses sliding sums along each residue class and compares the smallest four tests with direct summation. Run `bash scripts/verify.sh structural` for the Lean implications without the large trace.
