REPORT:

No counterexample for \((n,m)=(3p,6p)\) at any of the **302 primes \(5\le p\le2003\)**. At \(p=5\) the non-cyclotomic part is \(2\); in the other 301 cases it is irreducible over \(\mathbb Q\). The proposed **split-quartic mechanism is ruled out for every prime \(p>5\)** when the residual trace is irreducible. A counterexample in this family would therefore require the residual trace itself to split.

**Exact residual.** Let \(L_0=2,\ L_1=t,\ L_{i+1}=tL_i-L_{i-1}\), \(j=(p+1)/2\), and \(\epsilon=1\) if \(p\equiv5,19\pmod{24}\), otherwise \(0\). Put
\[
H_p(t)=\frac{L_j(t)+L_{j-1}(t)-1}{(t+1)(t^2-3)^\epsilon},\qquad d=\deg H_p.
\]
The full cyclotomic part is \(\Phi_{24}(x)^\epsilon\), and removing it gives exactly \(2x^{2d}H_p(x^2+x^{-2})\).

To check completeness, a torsion zero of the numerator satisfies \((x+x^{-1})(x^p+x^{-p})=1\). If \(x\) has order \(N\), some unit \(a\bmod N\) lies within \(2\) of \(N/4\). Thus \(1/2\le |x^a+x^{-a}|\le8\pi/N\), so only \(N\le50\) need checking. Exact reduction modulo \(\Phi_N\) gave orders \(3,6\), canceled by the denominator, and order \(24\) precisely in the two stated residue classes. Order \(10\) required an even exponent. No multiplicity is missed: in \(u=x+x^{-1}\), the numerator \(P(u)=uL_p(u)-1\) reduces to the squarefree \(u^{p+1}-1\bmod p\), and \(x=\pm1\) are not zeros.

**Example certificate.** At \(p=563\), the degree-281 polynomial \(H_{563}\) has squarefree modular factor degrees
\[
\bmod 2:\ (2,34,121,124),\qquad
\bmod 3:\ (1,4,5,12,42,45,172).
\]
Their only common subset sums are \(0,281\), proving rational irreducibility. Here \(\epsilon=0\): the pair \((1689,3378)\) has no cyclotomic factor, and its non-cyclotomic part is irreducible of degree \(1124\).

**Why the quartic cannot split.** Suppose \(p\ge7\) and \(H_p\) is irreducible, with root \(t\). Since \(P(2)=3\) and \(P(2\cos(\pi/(2p)))=-1\), the torsion classification gives a residual root with \(-2<t<2\). Hence neither \(t-2\) nor \(t^2-4\) is a square in \(\mathbb Q(t)\).

For \(t+2\), put \(m=(p-1)/2\), \(C=u^4-4u^2+1\). If \(t+2\) were a square, \(H_p(u^2-2)\) would be a signed norm \((-1)^{\deg f}f(u)f(-u)\) for monic integral \(f\). So would \(F=P/C^\epsilon=(u^2-1)H_p(u^2-2)\). For odd \(m\) this is impossible at \(u=0\): the norm sign is positive but \(F(0)=-1\).

For even \(m\), write \(A=L_{m+1}(u)\), \(B=L_m(u)\), so \(P=A^2+B^2-5\). A signed norm modulo \(4\) is determined by its monic factor modulo \(2\). Comparing with the signed norm of \(A+B+1\), and using \(C=(u^2+1)^2-6u^2\), gives the necessary identity in \(\mathbb F_2[u]\)
\[
B^2+B=\epsilon u^2\left(\frac{A+B+1}{(u^2+1)^\epsilon}\right)^2.
\]
For \(\epsilon=0\) the leading coefficient contradicts it. For \(\epsilon=1\) and \(m>2\), the coefficient of \(u^{2m-2}\) is \(0\) on the left and \(1\) on the right: the quotient has both leading coefficients \(1\). Thus \(t+2\) is nonsquare as well.

The three nonsquares give \([\mathbb Q(t)(\sqrt{t+2},\sqrt{t-2}):\mathbb Q(t)]=4\), exactly the degree of a root of \(X^4-tX^2+1\). This settles the lift for unbounded \(p\); **irreducibility of \(H_p\) beyond the tested range remains open here**.
