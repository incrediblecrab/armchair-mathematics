REPORT:
**No counterexample.** The exact orbit sweep tested all 35,171 exponent pairs at all 23 primes \(7\le p\le101\). The smallest gap was \(d-p=2\). Moreover, the paper’s Lemma 7.3 yields a proof that **every nonplanar \(p\)-point set determines at least \(p+2\) directions**, so a larger monomial search cannot succeed.

| Primes in the sweep | Minimum \(d\) | Exponents attaining it |
|---|---:|---|
| \(p=3h+1\) | \(p+2\) | Uniquely \((h+1,2h+1)\) |
| \(p\equiv2\pmod3\) | \((3p+1)/2\) | \(((p+1)/2,p-1)\), with one additional tie each at \(p=29:(8,15)\), \(p=53:(27,40)\), and \(p=101:(51,76)\) |

Direct enumeration of unordered point pairs reproduced the entire normalized direction set for every minimizer. For example, \((t,t^3,t^5)\) over \(\mathbb F_7\) has exactly nine directions: their representatives are \((1,y,z)\) with
\[
(y,z)\in\{(0,3),(0,5),(0,6),(1,1),(2,4),(3,4),(4,2),(5,1),(6,2)\}.
\]

**Why \(d\le p+1\) is impossible.** Translate a nonplanar \(p\)-point set \(A\) to contain \(0\), so it spans \(\mathbb F_p^3\). Let \(F=M_{A,r}\) be its first nonzero moment polynomial; Lemma 7.2 gives \(1\le r\le p-2\). Choose one vector \(v_L\ne0\) per determined direction and put \(G(X)=\prod_L(v_L\cdot X)\), of degree \(d\). If \(G(u)\ne0\), the values \(a\cdot u\) for \(a\in A\) are pairwise distinct and hence exhaust \(\mathbb F_p\). Thus \(F(u)=\sum_{t\in\mathbb F_p}t^r=0\). Consequently \(FG\) is a **nonzero polynomial** vanishing at every point of \(\mathrm{PG}(2,p)\).

By the vanishing ideal (7.17), write \(FG=\det(X^{[p]},X,U)\), with \(U\) homogeneous of degree \(e=r+d-p-1\ge0\). For each \(L\), substitute \(X=Ys+Zt\), where \(s,t\) are an \(\mathbb F_p\)-basis of \(v_L^\perp\). The factor \(v_L\cdot X\) makes the left side identically zero. The right side becomes
\[
(Y^pZ-YZ^p)\det(s,t,U(Ys+Zt)).
\]
The first factor is a nonzero polynomial, so the second vanishes identically. Hence \(v_L\cdot X\mid v_L\cdot U\) for every determined direction, precisely the divisibility hypothesis of Lemma 7.3.

If \(d\le p+1\), then \(e\le r\), so that lemma forces \(U=qX\). This makes the determinant identically zero, contradicting \(FG\ne0\). Therefore \(d\ge p+2\), and the nine-direction graph at \(p=7\) attains this stronger bound.
