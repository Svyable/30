# What an early return to a black interval costs

For the single black seed let H(w) be the number of different words at sites
0, −1, …, −w as time ranges over all nonnegative integers. The observations
always start at the centre. There are w+1 cells in each word.

[ReturnFront.lean](../Thirty/ReturnFront.lean) proves two unconditional bounds.

| Theorem | Conclusion |
|---|---|
| `all_widths` | Some fixed C satisfies 6 H(w) + C ≥ 7w for every w. |
| `bands` | For every sufficiently large m, some w in [14m, 22m] has 14 H(w) + C′ ≥ 17w, for a fixed C′. |
| `cofinal` | In particular the upper limit of H(w)/w is at least 17/14. |

The constants come from an existential tail-rank theorem. These are asymptotic
results. The earlier explicit finite samples remain useful at small widths.
The previous in-repository cofinal coefficient was 71/60. The new coefficient
exceeds it by 13/420.

## The finite counting step

Suppose a row at age T ≥ n is black throughout [−w,−c], where n ≤ c.
If w ≥ c+5n+8 then H(w) ≥ w+n+1 (`of_solid`). The more precise part of
the proof works even when w is only c+3n+8 or larger.

1. The moving left edge distinguishes all ages 0 through w. Consider the
   rows at ages T, T−1, …, T−n+1. They are mutually distinct. Indeed if
   T−j and T−k agreed, j < k, advancing them k ticks would identify a black
   cell at time T with a white cell in the interior at T+k−j. A solid black
   interval becomes white in its interior in one tick and then loses at
   most one white cell at either end per tick.
2. If none of those n rows matches ages 0 through w, the count is complete.
   Otherwise let i be the least predecessor index giving a match at some
   age t ≤ w. Count the first i predecessors. Advancing the match i ticks
   puts a black interval [−w+i,−c] at age t+i. Take the *earliest* age y
   with this interval. Support gives w−i ≤ y ≤ w+i.
3. At age y+1 the rightmost black cell q at or west of −w+i lies between
   −y−1 and −w+i. All cells from q+1 through −c−1 are white. This marker
   moves one site east each tick while its white gap lasts. Write e=q+w.
   A marker after h positive steps, inside the observation window, certifies
   a first visit whenever

   $$3e+4h+2(y+1-w)\le w-c-1.$$

   Indeed, a copy at age z must have z ≥ w−e−h by support. A copy during
   the motion would put the mark in the white gap at z. For an earlier
   copy, propagate the mark from z to y+1 to get the same contradiction.
   This is the ordinary front argument of the kit. The separate lemma
   `escape` records the lower bound on lag if the visit is repeated.
4. Each such forward row must also avoid all i previously counted
   predecessors. The gap stays white for j more steps at an interior site
   whenever e+2h+2j < w−c−1. A match with T−j would make that site black.
   This check is separate from proving a first visit.
5. When y < w, take h=w−y+x for 0 ≤ x < n−i. The two inequalities hold if
   w ≥ c+5n+8. When y ≥ w there is a saving. Let
   b=max(1,−e) and m=min(y−w,max(0,e)). Use up to m of the ages
   y−m+1,…,y, then h=b+x−m for m ≤ x < n−i. These earlier ages are
   first visits by the minimality of y. A match between y−l and T−j
   would give an earlier slab for j < l, a black cell in the white cone
   for j > l, or a wider slab swallowing q at the next tick for j=l.
   Now w+i ≥ c+4n+8 suffices. The formal proof checks all boundaries,
   including when m exceeds the remaining number of words needed.

## From a shortfall to a fixed age

Molina and collaborators prove that, for some fixed D, at least w−D+1
words recur for all sufficiently large w. If H(w) < w+n+1, the kit's
`vocabulary_or_black` at cutoff n+D therefore supplies arbitrarily late
solid intervals covering [−w,−(n+D+2)]. Taking c=n+D+2 proves the first
bound by choosing n=⌊(w−D−10)/6⌋ once w ≥ D+10.

For the second bound take w=14m+4D+100 and n=3m. A shortfall yields a
black interval on [−w+n,−(n+D+2)] at an age y with

$$11m+4D+100\le y <15m+D+10.$$

This uses the saving in step 5 whenever y ≥ w. At consecutive scales
the possible ages differ by at most 4m. The intervals share at least
8m+1 sites, so the earlier one's white interior precludes any different
age for the later one. Kurtuluş's variable-cutoff lock formalizes this
step. From m through m+⌊m/2⌋ the age would stay fixed, while its required
lower bound overtakes its original upper bound. Hence some width succeeds.

## What remains for Problem 1

An eventual centre period P after T would imply
H(w) ≤ T + P ⌊9(39/32)ʷ⌋ by the kit's five-cell bound. Even the sharper
channel estimates still allow exponential growth. The linear lower bounds
above are compatible with this. A proof that H(w)/(39/32)ʷ is unbounded
would suffice. No such claim is made here.

## Prior work

The proof builds on the pinned PrizeKit results of
[Galindo and collaborators](https://github.com/WolframInstitute/Rule30PrizeKit/pull/423)
for moving fronts,
[Molina and collaborators](https://github.com/WolframInstitute/Rule30PrizeKit/pull/464)
for the horizontal language, tail rank and inverse black intervals, and
[Kurtuluş and collaborators](https://github.com/WolframInstitute/Rule30PrizeKit/pull/638)
for varying the cutoff. See also the earlier [two-width proof](../Thirty/Propagation.lean).
