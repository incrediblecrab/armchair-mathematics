REPORT:

**No exceptional-gap hit:** all \(7\cdot6\cdot24=1008\) specified triples have \(\gcd_{\mathbb Q[x]}(N,Q)=1\). Thus the reduced denominator of the aligned-cut continuation \(N/Q\) has degree \(r(a+1)+b+1=|P|\) in every case. This rules out the proposed cancellation mechanism throughout the tested range, but not cancellation after summing over rotations.

The modular computation is an exact certificate. Set \(K=D_a(1-F_b)-D_b(1-F_a)\). Since
\[
(1-F_a)N=D_aQ-F_a^rK,\qquad \gcd(F_a,Q)=1,
\]
every common factor of \(N,Q\) divides \(K\), also modulo \(65537\). The computed \(\gcd(\bar K,\bar Q,\bar N)\) was \(1\) for every triple. No rational factor could disappear on reduction: the leading coefficients of \(F_2,\ldots,F_8\) were \(2,6,12,24,48,96,192\), so \(65537\) preserves the degree of \(Q\) and hence of every primitive integer factor of \(Q\).

**The conjecture itself is false** by the separate counterexample supplied in the notes, not by this search. For \(S=100,\ L=1000\), the primitive necklace \(P=(SL)^2(LS)^2\) has length \(28\), while \((1-T)(1+T^2)\) clears the denominator of \(H_P\), with \(T=(x^2+2x^3)(x^2+4x^3+6x^4)\). That clearing polynomial has degree \(21\).
