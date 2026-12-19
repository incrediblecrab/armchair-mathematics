REPORT:

No counterexample exists if Lemmas 7.2–7.3 of the supplied paper hold as stated. Applied to the product of the distinct chord-direction factors, they give the stronger bound **\(|D|\ge p+2\)** for every nonplanar \(p\)-point set. The ray construction attains this bound.

**Exact computation.** For every prime \(5\le p\le61\), the extension-field search covered every admissible progression \(v_i=\alpha^i\) and every divisor \(k\ge3\) of \(p-1\). For example, at \(p=13\) the exact minima for \(k=3,4,6,12\) were respectively \(15,19,21,37\). The minimizing LCM root sets were checked against normalized pairwise differences. For \(k=3\), an exact certificate works for every prime \(p\equiv1\pmod3\): take \(h=(p-1)/3\), let \(H\) be the order-\(h\) subgroup, and use the three coordinate vectors as bases. The set has \(1+3h=p\) points and contains \(0,e_1,e_2,e_3\), certifying nonplanarity. Its directions are exactly the three axes and
\[
[e_i-t e_j],\qquad i<j,\quad t\in H.
\]
Distinct supports distinguish the three pairs, and the coordinate ratio distinguishes each \(t\). Thus there are exactly \(3+3h=p+2\) directions.

**Why more chord coincidences cannot beat this.** Translate any nonplanar \(p\)-point set \(A\) to contain zero. Let \(D\) be its directions, \(d=|D|\), and form \(G(X)=\prod_{[w]\in D}(w\cdot X)\), using one representative per direction. By Lemma 7.2 there is a first nonzero moment \(F=M_{A,r}\) with \(1\le r\le p-2\). If \(G(u)\ne0\), the \(p\) projections \(a\cdot u\) are distinct, so \(F(u)=\sum_{t\in\mathbb F_p}t^r=0\). Hence \(FG\) is a nonzero polynomial vanishing on all rational projective points.

By (7.17), this gives \(FG=\det(X^{[p]},X,U)\) with \(U\) homogeneous of degree \(e=r+d-p-1\ge0\). For every \([w]\in D\), choose a basis \(b,c\) of \(w^\perp\). Substituting \(X=sb+tc\) gives the polynomial identity
\[
0=(s^pt-st^p)\det(b,c,U(sb+tc)).
\]
The first factor is not the zero polynomial, so \(w\cdot X\) divides \(w\cdot U\). These are exactly the divisibility hypotheses of Lemma 7.3. If \(d\le p+1\), then \(e\le r\), and that lemma forces \(U=qX\). The determinant would be identically zero, contradicting \(FG\ne0\). Thus \(d\ge p+2\): the counting method works, but the counterexample route is ruled out.
