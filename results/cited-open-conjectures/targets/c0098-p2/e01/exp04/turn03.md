REPORT:
**No counterexample.** The exact orbit count \(D=kN+nJ+\epsilon\) gave \(D\ge p+2\) for all 171,389 admissible parameter triples over the 170 primes \(5\le p\le1021\). Direct enumeration of normalized point-pair differences agreed for all 216 triples with \(p\le31\). Every section tested is nonplanar: it contains zero, and a containing plane would force a nonzero polynomial \(a+bU+cU^s\) of degree \(s<k\) to vanish on all \(k\)th roots of unity.

**The closest family attains \(p+2\) exactly.** All 82 cases with \(D-p=2\) had \(k=3,s=2\). This persists for every prime \(p\equiv1\pmod3\): the three ray vectors \((1,U,U^2)\) are linearly independent by Vandermonde. Each pair of rays contributes exactly \(h=(p-1)/3\) cross-ray directions, since the ratios of their parameters form a coset of size \(h\). Independence makes these three collections disjoint from one another and from the three ray directions. Thus \(D=3h+3=p+2\). For example, at \(p=7\), the section \((t,t^3,t^5)\) has \((N,J,\epsilon)=(2,1,0)\), hence nine directions; the three point vectors at \(t=1,3,2\) have determinant \(1\bmod7\).

**The paper’s Lemmas 7.2–7.3 also rule out an exception beyond the search.** In fact, translate any nonplanar \(p\)-point set \(S\) to contain zero. Let \(F=M_{S,r}\) be its first nonzero moment, with \(1\le r\le p-2\) by Lemma 7.2, and let \(G(X)\) be the product of \(v\cdot X\) over one representative of each determined direction. Whenever \(G(u)\ne0\), the \(p\) values \(u\cdot x\), \(x\in S\), are distinct and hence run through \(\mathbb F_p\). Their \(r\)th powers sum to zero. Thus \(FG\) vanishes on \(\mathrm{PG}(2,p)\).

By (7.17), the nonzero polynomial \(FG\) can be written as \(\det(X^{[p]},X,U)\), where \(U\) is homogeneous of degree \(e=r+D-p-1\ge0\). If \(D\le p+1\), then \(e\le r\). For each chord vector \(v\), choose an \(\mathbb F_p\)-basis \(a,b\) of \(v^\perp\). Substituting \(X=Ya+Zb\) gives the polynomial identity
\[
0=(Y^pZ-YZ^p)\det(a,b,U(Ya+Zb)),
\]
because \(v\cdot X\) divides \(G\). The first factor is not the zero polynomial, so \(v\cdot X\) divides \(v\cdot U\). This holds for every chord, and Lemma 7.3 therefore forces \(U=qX\), contradicting \(FG\ne0\). Consequently **\(D\ge p+2\)**: using the paper’s stated lemmas, the conjecture holds, and the tested \(k=3\) family shows the stronger bound is sharp.
