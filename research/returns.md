# Two short return words forced by a repeating centre

[Rule 30 theorem](../Thirty/Branching.lean) · [Finite graph proof](../Thirty/Returns.lean)

Suppose the single-seed centre begins a proposed period of length $p>0$ at
time $T$. Divide time into blocks of $p$ ticks. At the start of each block
record an arbitrary state $q(i)$ in a set of size $M$, for example the six
bits immediately east of the centre, so $M=64$. On the edge from $q(i)$ to
$q(i+1)$ write the block of $p$ masked bits

$$m(t) = c(t) \lor \mathrm{cell}(t,1).$$

Take $H_0=0$ and $H_{j+1}=2(H_j+M)+\lfloor T/p\rfloor+1$.
Keep only the transitions actually seen in the first $H_M$ blocks.

**Finite alternative.** Either the proposed period fails by time
$T+pH_M$, inclusive, or the graph has two loops at the same state,
each of length at most $M$, with output words $u,v$ satisfying
$uv\ne vu$. Hence the graph admits at least $2^r$ distinct outputs
at length $r d$ for every $r$, for one $1\le d\le 2M$.
This uses an injective encoding by the two equal-length words $uv,vu$.

All edges come from the orbit. Their arbitrary concatenations need only
be walks in the recorded graph. Counting them as actual subwords of the
single-seed sequence would give an unjustified entropy claim.

## Why a finite deadline works

1. Two of the $M+1$ observations at block indices $H_j$ coincide.
   Call their indices $a<b$. The interval between them is a closed walk.
2. Every edge of that walk lies on a loop of length at most $M$. Take
   the remaining walk back to its source and erase repeated vertices.
3. Suppose all short loops at each base commute in output. At a fixed
   vertex choose one nonempty short loop $u$. The unique infinite word
   $f$ with $uf=f$ satisfies $vf=f$ for every other short loop $v$
   there, since $u(vf)=v(uf)=vf$. Rotating an edge's short loop by
   one position transports this prediction to its target. Induction
   forces the entire closed walk to match the first loop's repetition,
   of period $d\le M$ in blocks.
4. The horizon ensures $T+bp\ge 2(T+(a+d)p)$. Set $s=T+ap$ and
   $t=T+(a+d)p$. The proposed centre period and the forced mask period
   give identical centre windows of length $t+1$ and identical mask
   windows of length $t$ starting at $s$ and $t$. The PrizeKit theorem
   [window_jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)
   rules this out by reconstructing the left edge at site $-t$.

## Scope

Any proposed strip graph containing the recorded transitions inherits
the two loops. Thus a certificate ruling out such a pair suffices to
exclude a candidate. This works even when different parts of a graph
admit different repeating outputs. The required certificate for every
candidate period remains open. The [two-cut proof](rank.md) gives
concrete exclusions by analyzing two possible tails directly.
