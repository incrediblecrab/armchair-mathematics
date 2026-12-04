REPORT:

**No counterexample exists in the tested band.** For \(\mu=(6,4,3,1)\), all 58 dominated targets \(\lambda\) of length at least six have
\[
[q^d s_\lambda]\frac{J_\mu(x;q,q^k)}{(1-q)^{14}}\ge 0
\qquad\text{for every }k\ge1,\quad 2k\le d<3k.
\]
Together with the 25 shorter targets already certified in the research log, this covers the whole Schur expansion for this \(\mu\) in the band. It does not settle Haglund’s conjecture in general.

I computed the \(t^0,t^1,t^2\) Schur vectors from the 83-dimensional Gram system of (2.1), fixing the top coordinate by (1.1). Writing \(d=2k+r\) and \(k=r+1+s\), I tested the exact coefficient \(B(r,s)\) without assuming its minimum occurs at \(s=0\).

| Region | Exact certificate across 58 targets |
|---|---|
| \(0\le r,s<24\) | 33,083 positive values, 325 zeros, no negatives; smallest positive value \(1\) |
| \(0\le r<24,\ s\ge24\) | All 19,488 forward differences of orders \(0\) through \(13\) at \(s=24\) positive; minimum \(8{,}186\) |
| \(r\ge24,\ s\ge0\) | All 6,090 mixed forward differences of total order at most \(13\) at \((24,0)\) positive; minimum \(8{,}186\) |

The tails have degree at most 13 and the quadrant has total degree at most 13. These differences are their Newton coefficients, so positivity certifies every lattice point in both infinite regions. The 325 finite zeros are therefore the only zeros.

The largest cancellation yielding zero was at \(\lambda=(6,4,1,1,1,1)\), \(k=2\), \(d=5\). The \(t^0,t^1,t^2\) contributions were respectively \(105,-122,17\), giving **exactly zero**, not a negative coefficient.
