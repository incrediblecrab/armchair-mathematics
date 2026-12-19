REPORT:

No counterexample occurs in the proposed bands. For each \(p=1,2,3\), the normalized coefficient is **strictly positive at every degree \(3k\le d<5k\), for every integer \(k\ge1\)**. This rules out the first-collision hypothesis for these three pairs, but does not settle Conjecture 1.5.

All 486 requested coefficients were positive. In the preceding band the minimum was \(1\) at \(d=3k\) in every case. The collision-band minima were:

| \(p\) | \(k=11\), at \(d=44\) | \(k=23\), at \(d=92\) | \(k=47\), at \(d=188\) |
|---:|---:|---:|---:|
| 1 | 37,761,287 | 149,512,833,843 | 1,542,227,268,394,683 |
| 2 | 388,597,951 | 8,189,231,644,323 | 710,747,461,803,499,683 |
| 3 | 3,052,996,159 | 339,698,885,833,683 | 263,922,907,830,878,427,603 |

**Exact layers.** I computed the monic coefficients by triangular orthogonalization through \(q^4\), then multiplied by the integral-form factor \(\prod_{x\in\lambda}(1-q^{\operatorname{arm}(x)}t^{\operatorname{leg}(x)+1})\). Recomputing the Gram entries with Jacobi–Trudi strip chains without truncating \(t\) gave \(C_0=C_1=C_2=0\) and, writing \(S=1+t+t^2\),
\[
C_3=\frac{(1+t)^u S^v}{(1-t)^m},\qquad C_4=R\,C_3.
\]

| \(p\) | \((m,u,v)\) | \(R\) |
|---:|---:|---|
| 1 | \((16,2,2)\) | \(3-3t^3-2t^4\) |
| 2 | \((20,4,2)\) | \(3+2t-3t^3-4t^4-2t^5\) |
| 3 | \((24,4,4)\) | \(S(3-t-2t^3-2t^4)\) |

**Why the collision cannot turn negative.** Put \(c_r=[t^r]C_3\). These coefficients are positive and nondecreasing. For \(r<k\), \(c_{k+r}\ge m c_r\): for each weak composition \(a\) of \(s\) into \(m\) parts, the maps \(a\mapsto 2a+e_i\) give \(m\) distinct compositions of \(2s+1\), distinguished by their unique odd part. Applying this bound to each numerator monomial \(t^j\) uses \(k+r-j\ge 2(r-j)+1\) for \(j\le r\).

The sums of the absolute values of the negative coefficients of \(R\) are \(N=5,9,13\), respectively. Thus \([t^r]C_4\ge -N c_r\), and the actual coefficient at \(d=4k+r\) is at least
\[
c_{k+r}+[t^r]C_4\ \ge\ (m-N)c_r=11c_r>0.
\]
The isolated \(C_4\) layer does eventually turn negative, first at offsets \(96,108,127\), respectively. Those signs never survive the collision.
