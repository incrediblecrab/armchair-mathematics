REPORT:
No counterexample. For \(p=q+1\), \(10000\le q\le250000\), and \(k\in\{6,10,14,15,21\}\), **none of the 544004 eligible \((q,k)\) pairs had an exponent interval containing an integer**. This excludes every \(s\ge12\) in this family, without a height cutoff. There were zero retained exponents, zero exact power comparisons, and zero wins.

The exclusion follows directly from \(P=Dpkq\), where \(D=|p^s-kq^s|\). A win \(M^2>P^3\) would force
\[
|s\log(1+1/q)-\log k|
=\log(1+D/M)<\frac{D}{M}
<\frac{1}{M^{1/3}pkq}<q^{-6},
\]
since \(M>q^s\), \(p>q\), and \(s\ge12\). The scan enclosed every such exponent using certified 160-bit dyadic bounds for \(\log k\) and the fourth and fifth alternating sums for \(\log(1+1/q)\).

The eligible pair counts were \(80001,96001,102858,128001,137143\), respectively. The closest enclosing interval to an integer occurred at \(k=14,\ q=152460,\ s=402352\); even there the distance was at least \(364654/10^{12}\) in exponent units. The proposed resonance is ruled out in this window; the general conjecture remains unresolved.
