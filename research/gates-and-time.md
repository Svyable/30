# Period two and the cost of reading an input

These results use only the single-seed centre and the PrizeKit's one-tape
machine. The period-two results are conditional. The machine results
identify what one can prove from locality of the first few reads.

## A threshold for the eastern neighbour

Suppose the centre alternates from some time T onward. At a white start S
count black cells in column +1 at times S, S+2, …, S+2(n−1). Call the count
K(S,n). [GateDrift](../Thirty/GateDrift.lean) proves the following.

There is a white S ≥ T and **one fixed sign** ε in {−1,+1} such that for
every j,n ≥ 0,

$$
\varepsilon\,4\left(29K(S+2j,n)-7n\right)
\ge \left\lfloor\log_2\left(1+\left\lfloor
\frac{n}{\lfloor S/2\rfloor+j+59}\right\rfloor\right)\right\rfloor-215.
$$

For any fixed late white start the signed excess tends to infinity.
A limiting proportion of 7/29 remains possible since the gap is additive.
If arbitrarily late white starts give windows with 29K−7n ≥ 54 and
others with 29K−7n ≤ −54, the centre cannot eventually alternate.
The windows may have different lengths. Establishing both kinds of
windows arbitrarily late remains open.

### Where the sign comes from

We use the 662 states of the
[PrizeKit gate cover](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30Certificates/GateCover.lean)
of Gareth Herbert and collaborators (R30-20261224-c2b913).
A state has a rank that cannot increase along the observed path. It
eventually stabilizes. Its parity selects the sign. A potential between
0 and 215 pays for the signed discrepancy on each transition. A run of
tight transitions follows a 29-periodic template. The kit's quantitative
masked Jen theorem forces a defect in each of a sequence of doubling
intervals. Each defect earns at least one unit of slack. Summing the
inequalities leaves at most 215 units of endpoint loss.

Run `python3 scripts/gate_drift.py /path/to/Rule30PrizeKit` to recover the
labels from the pinned table. The script finds strongly connected
components, solves finite potential inequalities and checks the critical
cycles. Lean checks every label against both exits and proves the path
argument. A finite cover can admit paths that the actual seed never takes.

## Exact cost of bounded inspection

The machine reads binary digits from the least significant end.
[Dispatch](../Thirty/Dispatch.lean) proves that finishing by step t+1
requires either a blank within those reads, or one common answer among
all inputs at least 2ᵗ with the same t+1 low bits. For any fixed depth K,
one machine attains all such opportunities for t < K, simultaneously.
On an unresolved input it rewinds the tape and runs a given correct
fallback, costing at most 2K extra steps. It adds K·2ᴷ+K states. The
finite table uses classical choice. No algorithm for deciding unanimity
of infinite classes is assumed or obtained.

In particular, some machine finishes every input by step k+1 **if and
only if** the centre repeats with period 2^(k+1) from time 2^k.
The specified onset is part of this statement. Arbitrarily large machine
tables are allowed.

[Coherent](../Thirty/Coherent.lean) proves the equivalence of the following.

- No power of two is an eventual period.
- There is one consistent path of low-bit residues rₖ modulo 2ᵏ. Every
  positive input of at least k bits in class rₖ requires at least k+1
  steps on every correct machine.
- For every k, the interval [2ᵏ,2ᵏ⁺¹) contains an input requiring at
  least k+1 steps on all correct machines. One choice is 2ᵏ+rₖ.

The forward proof follows a branch with arbitrarily deep disagreements.
The reverse uses the fixed-budget construction. Problem 1 implies these
statements, but excluding only dyadic periods does not exclude every
period. A bit-length bound is logarithmic in the numerical input and
does not establish Problem 3.
