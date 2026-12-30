# A finite state cost for fast Rule 30 computation

The [proof](../Thirty/Deadline.lean) uses the official one-tape machine,
with binary input starting at the least significant digit. A step can
read a symbol, then halt or write a symbol and move by at most one cell.
The tape alphabet can be arbitrarily large. Write Q for the number of
control states, which is `M.q + 1` in the kit.

**Theorem.** For each correct Q-state machine, at least 4096 − Q distinct
residue classes modulo 4096 contain an input n in [16384,262144) on
which the machine takes more than ⌊log₂ n⌋ + 2 steps. Thus meeting this
deadline throughout that interval requires at least 4096 states. The
deadline allows one step per input bit plus one for the first blank.
The bound applies to machines with arbitrary tape writes and reversals.

## Proof

For each low-12-bit residue r, require the following two deadlines.

- Every 15-bit input in the class finishes within 16 steps.
- Every input in the class with at most 18 digits and digit 14 set
  (numbered from zero) finishes within 19 steps.

If a class meets both deadlines, call it successful. The previously
verified [15-bit residue theorem](../Thirty/Residue.lean) ensures that
every 15-digit input has another input with the same 15 low bits but
the opposite answer. A successful machine must therefore inspect cell
15 on that 15-digit input. It can reach the blank in time only by
moving right on each of its first 15 steps. Every longer input with
the same 15 low bits follows that path through step 15.

Associate to a successful class the control state reached after reading
the first 12 bits. The next symbols are still untouched. On inputs
from the second deadline, the head has to reach position 15 after 15
steps. Even if it then reverses, the leftmost position it can read on
step 19 is 12. Thus two successful classes sharing this state must
return identical answers whenever their high digits agree.

For each r from 0 to 4095, form the 32-bit profile of centre values
at times 4096t + r, where 0 ≤ t < 64 and t mod 8 ≥ 4. These are exactly
the second deadline's inputs. All 4096 profiles are pairwise distinct.
Lean checks this by XORing the verified trace with each shift from 1
through 4095 and taking a bitwise OR across selected rows of length
4096. For each shift d the 4096 − d relevant positions are all set.
This covers 8,386,560 unordered pairs. Hence at most Q classes succeed.

## Scope

This proves a finite tradeoff for a fast lookup deadline. It supplies
no asymptotic time lower bound for one fixed machine. In particular a
solver with more states, or one that misses these small deadlines, is
not excluded by this argument. Wolfram's Problem 3 remains open.

To check the profile count independently, run
`python3 scripts/replay_deadline.py`. It evolves the full row as an
integer, extracts the centre at each step, and collects the 4096
profiles directly. This cross-check uses no Lean checkpoints or
pairwise masks. The kernel proof does not depend on the Python result.
