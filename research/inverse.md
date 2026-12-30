# Testing only the first free inverse bit

[Lean proof](../Thirty/Inverse.lean) · [Earlier width test](../Thirty/Width.lean)

Fix a candidate period $p>0$. At age $T$, use the actual right half of the single-seed row. Replay the first $d$ centre readings from $T$ with period $d$, where $d$ is a multiple of $p$ strictly larger than $T$. Read the bit forced at depth $d$ in the inverse row. Call it $I(T,d)$. This is the first bit whose input includes a repeated reading. Every inverse bit from $T+1$ to $d-1$ is automatically white.

There are just two candidate slacks $s=d-T$ at each start. Take the unique $s_0$ in $[1,p]$ for which $T+s_0$ is divisible by $p$, and also take $s_0+2p$. A test fires when either bit is black. For every cutoff $Q$, Lean proves

$$
\big(\forall t\ge Q,\ c(t+p)=c(t)\big)
\quad\Longleftrightarrow\quad
\big(\text{no test fires at any }T\ge Q\big).
$$

So Problem 1 is equivalent to cofinally many firings for each $p$. The existence of those firings remains open. The two repeat lengths vary with the age. This leaves the fixed alternating-wall overshoot problem separate. Counting two probes per start measures the number of inverse depths tested. Each probe still uses a growing observed prefix.

## Why this is exact

The [PrizeKit catalog, entry 22](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/equivalents/CATALOG.md) already describes the last-bit flip and the inverse realization criterion. We use that flip at a variable restart time to restrict the tests to two specific depths and give a matching lower bound for the resulting comparisons.

The [PrizeKit realization theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30Realization.lean) reconstructs each left cell by taking the next reading XOR an OR gate. For two prescribed traces agreeing before offset $d$, every gate encountered on the path from the last reading to the inverse bit at depth $d$ is identical. The XOR difference at the last reading therefore reaches that inverse bit unchanged. The true seed row is white beyond depth $T$. Consequently, for every $d>T$,

$$
I(T,d)=c(T)\oplus c(T+d).
$$

More generally, if the replay has any period $q>T$, its first black bit past the support occurs at exactly the first disagreement of the replay with the actual column, when such a disagreement exists. See `last`, `law`, `probe_eq`, and `exact_horizon`.

Given a failure at $T$ of the proposed period $p$, let $q$ be the smallest multiple of $p$ strictly larger than $T+p$. Then

$$
I(T,q+p)\oplus I(T+p,q)=c(T)\oplus c(T+p).
$$

The two probes share the future endpoint $T+p+q$. Exactly one fires. The slack of the first is in $[2p+1,3p]$ and that of the second is in $[1,p]$. This proves the difficult direction with no change of cutoff. The converse follows by iterating the proposed period.

## Why the third band matters

The upper slack $3p$ is sharp **for these equality comparisons on arbitrary binary sequences**. This is a limit on the comparison method, with no claim that a counterexample occurs on a Rule 30 orbit.

Let $F(n)$ be the second most significant binary bit of $n$, with value zero for $n<2$. It satisfies $F(2n)=F(2n+1)=F(n)$ for $n\ge2$. On residue zero modulo $p$ set $f(pk)=F(k+1)$, and set all other values to zero. At any late start $T=pk$ the only positive admissible slacks below $3p$ are $p$ and $2p$. They compare $F(k+1)$ to its two children, so neither comparison detects a difference. At other residues both endpoints are zero.

Nevertheless $F$ has arbitrarily long zero blocks immediately followed by a one, with jumps at $3\cdot2^j$. Restricting any eventual period of $f$ to residue zero by multiplication by $p$ gives a contradiction. More generally, `obstruction` puts a shifted copy of $F$ on any residue for which all allowed slacks lie in two consecutive admissible positions. In particular one slack per residue can never be sufficient in this model.
