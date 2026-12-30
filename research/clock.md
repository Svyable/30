# A counted family of impossible periods

Let `N(n)` count the distinct length-`n` words produced by `Thirty.Clock.words 1 n`. For every positive length, each of these words is impossible as an eventual repeating word for the single-seed centre, regardless of onset. This extends to every column of every configuration with a leftmost black cell. Every nonempty concatenation of the certified words has the same exclusion.

Lean checks the exact integer form of

$$
\frac{1.507962^n}{149} \le N(n) \le 1.507963^n.
$$

The upper bound applies only to this collection. The ratio to all $2^n$ written words tends to zero. Different words can be rotations or use nonminimal periods. Problem 1 remains open.

## The finite obstruction

Each node stores a set of possible six-cell strips immediately east of the column. Start from all 64 strips. To read a bit, update each strip by Rule 30 with that bit at its west side and either bit at its free east side. A black tick makes the OR of the column and its neighbour black. A white tick is allowed only when every strip gives the same neighbour colour. The check `Clock.checked` requires the next node to contain all updated strips and the output to be determined whenever an edge is present.

Consequently two occurrences agreeing through any tick on a path have equal OR at that tick. At a cut between words we can restart from all strips. This proves `determines` and `mixture`. At the single seed, if a word of length $P>0$ repeated from $T$ through absolute time $2(T+P)$ inclusive, the windows starting at $T$ and $T+P$ would agree on the column for $T+P+1$ ticks and on its OR for $T+P$ ticks. The kit's `Rule30FiniteMaskedJen.window_jen_col` excludes that by reconstructing the moving left edge. See `deadline`, `exclude` and `center`.

## Counting without enumerating words

The generator collects 812 reachable strip sets, partitions them by labelled successors and white response until stable, then takes the union of all sets in each of 120 classes. Long path counts provide candidate integer weights. The Lean proof needs only the local certificate, so correctness is independent of the construction and any minimality claim.

With zero weight on a missing edge, the sum of the two child weights at each live node lies between 1.507962 and 1.507963 times its own weight. Iterating this inequality bounds the total weight at depth $n$. Each live node weighs between the root weight 6,736,786,964 and $10^{12}$, giving the bound above. Paths of a given length spell different words because each bit determines a unique successor (`distinct`, `size`, `growth`).

Run `python3 scripts/build_clock.py --check Thirty/Clock.lean` to reproduce the table and compute sample counts by dynamic programming. For example, Python gives $N(100)=52{,}876{,}974{,}381{,}003{,}489$. The Lean growth and exclusion theorems hold for all lengths.

The construction builds on the kit's `Rule30StripCertificates`, `Rule30FiniteStrips`, `Rule30FiniteMaskedJen` and the tail-language idea of Katip Kurtuluş and collaborators in `Rule30LongRunTails`.
