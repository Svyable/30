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

## Lean results and reproduction

[Read the proof guide and remaining gaps](research/frontier.md). The main finite target is the exact minimum **T + P = 589805** over fits to the first 589824 centre bits. Other modules give an unconditional cofinal horizontal vocabulary bound of **71/60**, two exact balance criteria, and an aligned test sufficient for both P1 and P2. The same aligned test implies a logarithmic time bound. Unconditionally, every block of 262144 inputs starting at or above 131072 needs at least 4782939 total steps in the kit model. All three prizes remain open.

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
