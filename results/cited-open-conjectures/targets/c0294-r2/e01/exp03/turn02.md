REPORT:
**The fixed-order obstruction is sharp, but it does not give a counterexample.** The exact number of 2-balanced directed cycles, counted up to rotation over all class orders, is
\[
C_2(r)=\frac{r^3(r-1)^4}{2}\bigl(24r^3-52r^2+79r-54\bigr).
\]
For \(r=2,3,4,5\), this gives \(352,\ 78{,}408,\ 2{,}503{,}872,\ 32{,}656{,}000\), respectively.

Start with arcs of class difference \(+1,+2\bmod 5\), label \((B,A,C,D,E)=(0,1,2,3,4)\), and reverse each triangle \(a_i\to d_i\to b_1\to a_i\). Both semidegrees remain \(2r\). Every pair of anchors in \(A\) closes exactly the \(r^3\) paths \(b_1c_jd_\ell e_m\). Since all use \(b_1\), **zero** simple cycles take two laps of \(A,B,C,D,E\).

For the unrestricted count, I enumerated class words rooted in \(B\), weighted each index-equality pattern by its number of assignments, and multiplied by five to include all roots. At \(r=4\) the exact certificate is
\[
(W_0,\ldots,W_5)=(99041280,118947840,57062400,13678080,1639680,78720).
\]
Its alternating sum divided by ten is \(2{,}503{,}872\). All six leading terms are \(120\binom5j r^{10-j}\), as predicted.

An explicit 2-balanced cycle valid for **every** \(r\ge2\) is
\[
b_1\to c_1\to d_1\to b_2\to a_1\to d_2\to e_1\to a_2\to c_2\to e_2\to b_1.
\]
In fact, this family cannot refute the conjecture at any \(k\): for \(k<r\), take \(k\) laps of \(B,A,C,D,E\) on distinct vertices avoiding \(b_1\); for \(k=r\), Proposition 2.3 gives a Hamilton cycle. This rules out the family, not counterexamples elsewhere.
