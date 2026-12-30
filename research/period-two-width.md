# P1 — seed-synchronized forced-width obstruction (period two)

**Status:** written conditional implication and finite diagnostic; not a proof of exclusion of period two, not a prize result.

## Exact source and target

The [official period-two sideways module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean) proves that, given a right half R and an infinitely alternating center beginning black, there is exactly one compatible initial left half Ψ(R). Its exact-death theorem identifies how the first disagreement destroys alternation. Its CQ01 theorem concerns **every** finite right half.

Consider only the actual row of the single-seed orbit at time T with a black center. Write R_T for its right half. The actual left half is supported at depths at most T by the finite light cone.

**Restricted sufficient condition:** for every such T, the forced left row Ψ(R_T) has a black bit at some depth strictly greater than T.

This would exclude eventual period two of the actual central sequence, using the kit's no-eventual-constant theorem to handle the constant-period case. Indeed, if an eventual nonconstant period-two tail existed, choose a black starting time T on it. Actual left would equal Ψ(R_T) by sideways uniqueness, contrary to its support bound.

This relaxes the search from *all* finite right halves to the specific time-synchronized sequence of observed right halves. It neither proves CQ01 nor excludes other periods.

## Exact finite probe

Under a prescribed temporal center column c and driven right-neighbor column b, invert the Rule 30 local equation sideways:

`C_(i-1)(t) = C_i(t+1) XOR (C_i(t) OR C_(i+1)(t)).`

A length-(H+1) time column determines the left bits through depth H. Apply to the alternating center and its driven right neighbor. The independent control enumerates all 128 initial configurations on [-3,3], records actual columns with a position-set automaton, and reconstructs six true left bits from those columns.

At black start times T≤2048, all 1,002 cases have a forced black bit beyond depth T; the observed first overshoot is at most nine. This does **not** establish a universal bound. It supplies an exact, seed-specific intermediate question: bound the first black overshoot using the actual row's causal geometry, rather than arbitrary right halves or an arbitrarily long trace. Test any proposed functional bound aggressively.

- Reproduce: `python experiments/period_two_width.py --tmax 2048 --slack 32`.
- [Finite receipt](../receipts/period-two-width-2048.json).

The mechanism and credited prior results come from the official PrizeKit; no historical novelty claim. The universal overshoot bound remains open.

## Follow-up

The [4096-step run](../receipts/period-two-width-4096.json) has 2029 black starts. The first overshoot larger than nine is ten at T = 2171. At T = 4019 the gap reaches eleven. This refutes a proposed constant of nine, while leaving the unrestricted question open.

[Width.lean](../Thirty/Width.lean) proves the conditional implication, a finite discrepancy deadline, and a version for every period. For the period-two test only cofinally many successful black starts are needed. See the [frontier note](frontier.md).
