REPORT:

**Three consecutive rows cannot certify a counterexample to Conjecture 1.7.** For every odd prime \(p\) and every center \((p-1)/3\le m\le(p-3)/2\), the number \(U\) of nonresidues missed by rows \(m-1,m,m+1\) satisfies
\[
U\ge \left\lceil\frac{2p-3m-9}{10}\right\rceil
 \ge \left\lceil\frac{p-9}{20}\right\rceil.
\]
This is positive for \(p\ge11\). At \(p=7\) the only center, \(m=2\), misses two nonresidues; smaller primes have no such center.

**Exact certificate.** Computing the five signed cofactors in the proposed determinant over \(\mathbb Z[x,m]\) gave \(x\)-degrees \(8,7,6,5,4\). Thus \(L\) raises degree at infinity by at most eight. At \(d=3m-(p-1)\), the computed coefficient of \(x^{d+8}\) in \(L(x^d)\) reduces modulo \(p\) to
\[
192m^6(m+1)^3(2m+1)^2(3m+2)(4m+1).
\]
It is nonzero throughout the stated range: \(m,m+1,2m+1\) lie strictly between \(0\) and \(p\), and \(3m+2,4m+1\) lie strictly between \(p\) and \(2p\).

Now \(R=G/(1+x^{p-1})\) has leading exponent \(d\), so \(L(R)\ne0\). Its reduced denominator before applying \(L\) is \(H=\prod_{c\text{ missed}}(x^2-c)\): each nonresidue supplies two simple denominator roots, canceled exactly when one of the three rows hits \(c\). Hence \(W=H^5L(R)\) is a nonzero polynomial of degree at most \(d+8+10U\). Since \(LG=0\) and \(G=R+x^p(R/x)\), we have \(L(R)=-x^pL(R/x)\). An odd Legendre row divides \(G\) by \(x\), so \(R/x\) is regular at zero. Thus \(x^p\mid W\), giving \(p\le d+8+10U\), as claimed.

**Direct check.** Exact recurrence evaluation through \(p=3000\) tested all **98,751** centers in range, including **98,544** whose three row degrees suffice for a cover. There were no overlaps, bound violations, or covers. The best degree-eligible triple was \(p=13,m=5\): its three nonresidue root sets were \(\{5,7\},\varnothing,\{2\}\), missing half the columns. Here \(c=6\) even survives **all** rows: \(6^6\equiv-1\pmod{13}\), and \((Q_0(6),\ldots,Q_6(6))\equiv(1,1,2,7,7,7,4)\), with product \(1\). For \(1000<p\le3000\), the smallest missed fractions among degree-eligible triples were \(88/93\) for \(p\equiv1\pmod4\) and \(519/545\) for \(p\equiv3\pmod4\).

The consecutive-triple strategy is ruled out, not merely unsuccessful in the scan. The result does not rule out coverage by other rows and does not prove the full conjecture.
