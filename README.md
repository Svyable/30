# Svyable / 30

**Build what Wolfram can't ignore.** A prize-first, reproducible open research laboratory for the single-seed Rule 30 center column.

## Targets

The [official Wolfram Rule 30 Prizes](https://rule30prize.org/) offer three separate $10,000 awards for complete correct solutions. We work against the actual official statements, not easier substitutes.

| Lane | Target | Status |
|---|---|---|
| P1 | Exclude eventual periodicity of the center sequence | Open; primary lane |
| P2 | Prove or refute limiting frequency one-half | Open; primary lane |
| P3 | Establish the appropriate computational lower bound | Open; model-specific, separate lane |

The [official Rule30PrizeKit, pinned at 7d3db02c](https://github.com/WolframInstitute/Rule30PrizeKit/tree/7d3db02c24801be01b618a0d6514f565cda2dee4) defines the actual Lean constants, established reductions, and checker. Use Lean 4.35.0 and the pinned compatible Mathlib. Check current official definitions and prize eligibility before submission; P3 currently has a reference model and multiple non-equivalent formulations, and the kit's checker does not yet take it as a full prize claim.

## Ruling out repeating centres

- [Two cuts of a periodic word](research/rank.md). Lean excludes all finite mixtures of thirteen motifs separated by independently chosen white gaps of at least eleven, repeated after any onset.
- [Two probes per start](research/inverse.md). For each proposed period $p$, the first free inverse bit at two depths suffices to detect every failure on a tail. The maximum overshoot $3p$ is sharp for these comparisons on arbitrary binary sequences.
- [Two short return words](research/returns.md). If a period persists to an explicit deadline, every $M$-state observation graph must admit two noncommuting return words of length at most $M$ each. Exponential branching is proved in the graph.

These are partial results on Problem 1. The verification script runs the PrizeKit checker in partial mode on the return and drift results before the full kernel replay.

## Period two forces a frequency gap

[The eastern strip proof](research/equality-strips.md) excludes both equality patterns of the alternating-centre estimate. In Lean, any limiting frequency of black bits one site east at white centre ticks must stay at least $1/(29 \cdot 1897)$ away from $7/29$ under eventual alternation. A separate Python calculation excludes the wider interval $(13/55,25/103)$. Whether the centre eventually alternates remains open.

## Cancellation from the single seed

[The equivalent test](research/diagonal-test.md) · [Paired rows](research/pivot.md) · [Unconditional saving](research/loss.md) · [Exact budget](Thirty/BudgetCheck.lean)

The positive correlation budget satisfies $B(N)=o(N^2)$ **if and only if** every fixed width admits a passing stride at all sufficiently large powers of two. A pass uses one signed count at each of a finite list of lags, computed by restarting Rule 30 on cropped rows. The required strides remain open. A proof would settle both P1 and P2.

Lean gives the unconditional bound $B(N)\le N^2-5N\max(0,\lfloor\log_2 N\rfloor-5)$ and the exact value $B(589824)=242407408$. The finite check reaches every width through 70 at that horizon, for all admissible strides.

## Further results on the prize sequence

- [Distance from periodic words](research/spectrum.md). Any period up to 4,096 requires at least **255,903 bit changes** on the first 589,824 bits. Lean checks the exact signed correlation range across all positive lags. A subquadratic sum of positive correlations would settle P1 and P2.
- [Excluded periods](research/clock.md). An explicit collection of at least $1.507962^n/149$ distinct length-$n$ words cannot repeat forever after any transient, for every $n>0$.
- [Horizontal prediction](research/edge-bias.md). A pair of rows matching across a horizontal window and splitting at its western neighbour would suffice for P1 if such pairs occur at unbounded widths. A stronger empirical bound would imply normality.
- [State cost](research/deadline.md). Any correct machine meeting the bit-length-plus-one deadline on all inputs from 16,384 to 262,143 needs at least **4,096 control states** in the kit model.

## Lean results and reproduction

[The proof guide](research/frontier.md) covers the exact finite minimum **T + P = 589805** over fits to the first 589824 centre bits and the bound of 4782939 total steps on every 262144-input block starting at or above 131072.

- [Horizontal words](research/return-front.md) grow at least as 7w/6 up to an additive constant at all widths, and 17w/14 up to an additive constant at arbitrarily large widths. These bounds are unconditional.
- [The period-two test and machine bounds](research/gates-and-time.md) give a one-sided discrepancy condition at 7/29 and an exact criterion for a fixed time budget.
- [One estimate at factorial strides](research/factorial.md) would settle the first two prizes. The estimate remains open.
- [Average energy](research/mean.md) separates the two questions. A zero lower limit of the normalized sum would exclude every period. A zero limit would also give balance.

Run `bash scripts/verify.sh structural` for the general arguments, or `bash scripts/verify.sh` to include the 589824-bit certificate and machine-time bounds. Both use the pinned official definitions and audit the axioms.

## One estimate for two prizes

[The fixed-shift test](research/quartic.md) requires one integer inequality per scale. If it holds for all sufficiently large scales, Lean gives nonperiodicity and limiting frequency one-half. For nonperiodicity alone it suffices that each positive integer have arbitrarily large successful multiples. The inequality remains open beyond the finite tests.

## First research question

Let c(t) be the center bit at time t. For a proposed positive period p and a finite interval [T,T+L), define the mismatch count

`D(p,T,L) = #{t in [T,T+L): c(t) != c(t+p)}.`

P1 requires a mismatch at arbitrarily late times for every p>0. We investigate a stronger dyadic-block property: for each fixed p, sufficiently late dyadic time blocks always have a mismatch. It is not asserted to be true, and proving it would require a structural argument, not just a longer trace. P2 separately targets signed prefix discrepancy `2 * blackCount(n) - n = o(n)`. Track finite counterexamples, explicit boundary witnesses, and genuine reusable invariants.

The experiments use two independent implementations of the actual single-seed automaton. A finite test can exclude specific transient and period pairs or expose failure of a proposed uniform intermediate estimate; it cannot solve the infinite conjectures.

## Scope and verification

- Read the [official equivalent-form catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/equivalents/CATALOG.md) before proposing a mathematical result. Preserve attribution. Do not repackage a known equivalence as a discovery.
- Keep entropy of arbitrary initial-state walls separate from the deterministic central sequence. An entropy estimate only enters the prize lane if a proved bridge actually connects it.
- Use [Reverse Dependency Hunt](https://github.com/Svyable/snowball/pull/31) to identify exact missing obligations and reuse existing verified mechanisms.
- Separate conjectures, written reductions, numerical evidence, native proofs, independent replay, and official acceptance. No false prize or priority claims.
- Prefer the official kit's headline types and checker; audit only standard axioms, no sorry/admit/custom axioms/native shortcuts, and provide human-readable proof and independent replay. Any formal prize submission requires the verified human submitter under the official guidelines; do not contact committee members directly.
