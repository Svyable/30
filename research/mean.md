# Averaging over strides

[Mean.lean](../Thirty/Mean.lean) separates the two infinite questions by
the strength of cancellation that would suffice. Neither required limit is
proved. The statements refer to the centre of the actual single-seed orbit.

Write $z(t)=1-2c(t)$. For each positive stride $k$, take $m=16k^2$ and
$N=64k^4$. Define

$$
V_k(t)=\sum_{i=0}^{m-1}z(t+ik),\qquad E(k)=\sum_{t=0}^{N-1}V_k(t)^2,
\qquad A(K)=\sum_{1\le k<K} E(k).
$$

The index $K$ is excluded. Lean also includes $E(0)=0$.

| Sufficient hypothesis | Conclusion | Lean theorem |
|---|---|---|
| $\liminf A(K)/K^9=0$ | No eventual period | `Mean.aperiodic` |
| Same lower limit | At least $\lfloor\log_2 n\rfloor+2$ steps on each positive input in the kit machine model | `Mean.time` |
| $A(K)/K^9\to 0$ | Limiting black frequency one-half, and both conclusions above | `Mean.joint` |

A vote can be as large as $m$, so $E(k)\le 16384 k^8$. Summing gives the
elementary bound $A(K)=O(K^9)$. Any improvement to little-o suffices, with
no prescribed rate. The [original test](quartic.md) would give $O(K^7)$
by summing $E(k)\le 3072 k^6$ beyond a fixed threshold. Unlike the
[factorial test](factorial.md), this argument can tolerate failures at
every factorial. Even maximal contributions on that sparse set alone
amount to $o(K^9)$, since successive distinct positive factorials grow by
a factor of at least two. Conversely, control only at factorials gives no
direct upper bound on the sum of the intervening terms.

## Why a lower limit suffices for nonperiodicity

Fix a possible period $d>0$. For any $a>0$, suppose that

$$512da\,A(2dK)\le (2dK)^9.$$

Consider the $K$ multiples $dK,d(K+1),\ldots,d(2K-1)$. Their energies
are nonnegative and their sum is bounded by $A(2dK)$. Hence at least one
of them satisfies $aE(k)\le(dK)^8$.

A low value at a general large $L$ works as well. Set
$K=\lfloor L/(2d)\rfloor$. Then $2dK\le L\le 2(2dK)$, so the cost of rounding
down is at most a factor of $2^9$. Taking $a=d$ gives arbitrarily large
multiples $k$ with $dE(k)\le k^8$.

If a residue modulo $d$ were monochrome on $[N/2,2N)$, its $N/(2d)$
starts in $[N/2,N)$ would give unanimous votes. Every shift is a multiple
of $d$ and is shorter than $N$. Those votes alone give
$dE(k)\ge Nm^2/2=8192 k^8$, a contradiction. Thus **every residue of
every fixed modulus has both colours arbitrarily late**. This rules out
period $d$ after any transient. Powers of two give the claimed input
reading bound via [Rays](../Thirty/Rays.lean). That bound remains
logarithmic in the numerical input.

## Why the full limit suffices for balance

Fix a positive integer accuracy $a$. For large $n$ choose $K$ with
$4K^4\le n\le64K^4$ and $K\ge128a$. Apply the averaging argument with
modulus one and multiplier $(2a)^2$. Some $k\in[K,2K)$ satisfies

$$(2a)^2E(k)\le K^8\le m^2 n,\qquad 4amk\le n\le N.$$

Cauchy–Schwarz on the first $n$ votes bounds the absolute value of their
sum by $mn/(2a)$. Shifting the sign windows changes that sum from
$m\sum_{t<n}z(t)$ by at most $2m^2k\le mn/(2a)$. Thus
$a\,|2\,\mathrm{blackCount}(n)-n|\le n$, exactly the kit's accuracy
requirement. Selecting such a stride for **each** large prefix is where
the full limit enters. The proof gives no inference from low values at
rare horizons to the intervening prefix frequencies.
