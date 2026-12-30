# Two cuts for periodic Rule 30 columns

`Thirty.Rank.no_arrangement_center` excludes every nonempty finite concatenation of blocks of the form \(0^{11+k}u\), repeated forever after any onset. Each block can choose its own nonnegative integer \(k\) and any of the thirteen words \(u\) in the table. For example, it excludes a period made of eleven white cells followed by `101001`, then fifteen white cells followed by `1101111`. The internal short gaps of the motifs are allowed.

`Thirty.Rank.no_arrangement` proves the same statement for any column of a configuration with a leftmost black cell. Neither the number of blocks nor the period length is bounded. This is a partial exclusion for Problem 1. It does not establish nonperiodicity for an unrestricted period or a correlation estimate.

## Why one gap suffices for both checks

Use the six cells immediately east of the chosen column as a state in \(\{0,\dots,63\}\), with the nearest cell in bit zero. If the driver is \(a\), the observation is the OR of \(a\) and that nearest bit. The input just beyond the strip can take either value at every step. The pinned Prize Kit supplies the finite-strip evolution and the masked Jen theorem. In particular, a periodic column with a periodic observation would contradict the presence of the leftmost black cell.

Let \(Z=0^{11}\). Under \(Z\) all successors of the 63 nonzero states belong to the following set.

\[
 H=\{3,5,13,21,29,35,37,45,51,53,61\}.
\]

The Lean theorem `capture` checks this inclusion in \(H\). There are two tests for a word \(u\).

- On \(Zu\), every path ending at state zero must have started at zero and must have the same observation word.
- On \(uZ\), every path starting in \(H\) must end in \(H\) and have the same observation word.

For the repeating word \(Zu\), consider the strip at the start of each period. If it is ever nonzero, move the period boundary eleven ticks forward. The strip is now in \(H\), and the second test forces periodic observations forever. Otherwise every period ends at zero and the first test forces periodic observations. The two cases can have different observation words.

Both tests compose. For a join \(uZv\), the first reads \((Zu)(Zv)\) and the second reads \((uZ)(vZ)\). A single white tick also preserves both tests. This proves closure under arbitrary additional white padding and arbitrary finite nonempty mixtures. `Cover.join`, `Cover.pad` and `arrangement_cover` expose these steps separately.

## How to check a motif

`Relay` keeps a mask \(A\) of possible states and a mask \(D\) of paths that must be excluded if the response is to be forced. At each tick the checker adds to \(D\) every state in \(A\) whose observation disagrees with the proposed bit. It then takes both successor images. The zero-return check starts with every possible state and marks every nonzero one exceptional. At the end it checks that state zero is absent from the exceptional mask. The second check starts in \(H\) with an empty exceptional mask and checks return to \(H\) with no exceptional paths.

Each response below is a decimal integer with the first tick in its least significant bit. Responses on impossible zero returns are vacuous. `verifies_sound` proves the conditional statement regardless of reachability.

| Motif | Zero return on \(Zu\) | Start in \(H\) on \(uZ\) |
| --- | ---: | ---: |
| `1` | 3584 | 4089 |
| `11` | 6144 | 8191 |
| `1011` | 26624 | 32749 |
| `1101` | 22528 | 32751 |
| `1111` | 30720 | 32767 |
| `101001` | 124928 | 130997 |
| `1001111` | 249344 | 262137 |
| `1101111` | 251904 | 262015 |
| `10111111` | 518144 | 524029 |
| `101111111` | 1046528 | 1048061 |
| `1010011111` | 2045952 | 2096117 |
| `10000001111` | 3935744 | 4194297 |
| `100000000001` | 7343616 | 8376313 |

The Boolean checks use `decide +kernel`. A new motif can enter the same composition theorem by proving `verifies u a b = true` and applying `verifies_sound`. No assumption about statistical independence of the cells enters the argument.
