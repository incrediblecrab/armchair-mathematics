REPORT:
**\(g(D(26,8))=30\).** The absolute-trace sieve excludes many divisors, but it does not obstruct a 30-cycle. This parameter pair is not a counterexample.

**Exact certificate.** Use \(\mathbb F_8=\mathbb F_2[t]/(t^3+t+1)\), encoding \(a_0+a_1t+a_2t^2\) by \(a_0+2a_1+4a_2\). Starting at the all-zero edge, apply these coordinate-0 increment pairs, left then right, where exponents denote repetition:
\[
(6,1)^3\;(6,5)\;(4,4)^7\;(2,1)\;(6,1)^3.
\]
At each move, hold the opposite endpoint fixed and solve (1) for coordinates \(2\) through \(26\) in order, copying \(l_2\) to \(l_1\) immediately and keeping \(r_1=0\). Both endpoints returned to zero. The replay produced **30 distinct side-labeled vertices**, and all \(30\cdot25=750\) cyclic incidence residuals were zero, including those on the closing edge. This gives a 30-cycle; the paper’s lower bound \(26+4=30\) proves equality.

Of the **1,835,008** monic degree-seven \(b\) with \(b(0)\ne0\), **389,482** passed the trace sieve. Their **1,596,094** root choices yielded **319,170 complete peelings**—about one in five, not a count of distinct cycles. The certificate above came from \(b=s^7+2,\ d=3s^6+5s^5+7s^3,\ e=3s^7+5\).
