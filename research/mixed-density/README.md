# Mixed-rule prefix density

**Source draft; verification pending.** This arithmetic consequence of the
official mixed Rule 30/90 center formula does not resolve the original Rule 30
single-seed problem or any prize. Native donor:
[Rule30MixedOneCell](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7f9ebb41838074dc6fcaf0a13d936ca56c2021b/lean/Ruliology/CellularAutomata/Rule30MixedOneCell.lean),
blob `d900f0193e8cd9df203df47888a0eacfab434470`.
The official catalog credits Mateus Felipe da Silveira Vieira with Claude
(Anthropic); our independent arithmetic proof is AI-assisted. No priority claim.

Count ticks 0 through N−1. At A=4^h, the next A ticks are all black, and
the next 2A ticks alternate beginning with black. Complete paired blocks
contain 2A black among 3A ticks, yielding by induction
3C(A−1)+2=2A and 3C(2A−1)+2=5A. Partial blocks contribute r or ceil(r/2).
Thus 2N≤3C(N) and 6C(N)≤5N+2 for N≥1; upper bound equality occurs at N=2A.
These integer bounds imply ordinary real liminf 2/3 and limsup 5/6 along
the two geometric endpoint sequences (written consequence, not a named
Lean limit theorem). The odd-cells-free family inherits every count via
the official center law. No Mathlib is needed.

`Thirty/MixedDensity.lean` uses the official namespace so the leaf could
eventually fit the catalog path after human approval. The scoped verifier
must build actual pinned PrizeKit core dependencies, our warning-fatal leaf,
named standard-only audits, independent fresh replay and the pinned official
partial checker. `research/mixed-density/check.py` supplies independent
finite controls, not kernel verification. No external submission is made.
