REPORT:

No counterexample was found. For distinct \(n,m>1\) with \(\varphi(n)=\varphi(m)\), **every monic quartic divisor of \(\Phi_n+\Phi_m\) with constant term \(1\) is a product of cyclotomic polynomials**. This rules out that route to a counterexample; it does not prove Nicol’s conjecture.

For \(D<342\), exhaustive prime-power enumeration gave **660 indices** (largest \(1470\)), **112 totient groups**, **111 nonsingleton groups**, and **3,398 unordered distinct pairs**. After exact cyclotomic division with multiplicity, the remaining polynomial was **\(2\) in 85 cases**, **irreducible over \(\mathbb Q\) in 3,313 cases**, and **reducible in zero cases**. Exactly 677 sums had a cyclotomic factor; none had a repeated one. Each stripped product was multiplied back to recover the original sum. Modular factor-degree certificates for the trace polynomial, together with checks that its reciprocal lift did not split, settled 3,303 nonconstant cases; exact Capelli certificates settled the remaining ten.

The quartic exclusion also had an independent finite check. Write \(F=x^4+ax^3+bx^2+cx+1\). The root annulus gives \(|a|,|c|\le5\) and \(|b|\le11\). For all **2,530** triples with \(a\ne c\), there were **zero** eligible pairs satisfying the necessary integer divisibility
\[
F(257)\mid \Phi_n(257)+\Phi_m(257).
\]

For \(D\ge342\), a nonreciprocal candidate has conjugate-pair moduli \(\rho,\rho^{-1}\), with \(1\le |a-c|\le4(\rho-\rho^{-1})\), hence \(\rho>9/8\). The Möbius-product estimate then gives
\[
\log|\operatorname{Res}(F,\Phi_n)|>2D/9-72\ge4>\log16,
\]
contradicting the resultant bound \(1\) for ordinary pairs and \(16\) for odd doublings. Finally, at **every** \(D\), a reciprocal quartic has real traces: a nonreal quadratic trace would have imaginary part of magnitude at least \(\sqrt3/2\), exceeding the annulus bound \(100/71-71/100\). Since the sum has no real roots, both real traces lie in \((-2,2)\). All four roots are therefore on the unit circle, and Kronecker’s theorem makes the quartic a product of cyclotomic polynomials.
