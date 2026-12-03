REPORT:

**No counterexample.** For every prime \(p=6k+5\), the three rows \(I=\{2k,2k+1,2k+2\}\) miss at least
\[
U\ge \left\lceil\frac{p-3}{10}\right\rceil
\]
quadratic nonresidues, slightly strengthening the proposed bound. The only family prime with \(U\le2\) is \(p=5\), with one hole. Across all 153 family primes through 2000, the three rows hit only 1,718 of 69,516 nonresidues. The near-tiling hypothesis is dead for this triple; other rows can still hit its missed columns.

**Exact coefficient obstruction.** For the monic product \(T=\prod_{r\in I}Q_r/\operatorname{lc}(\prod_{r\in I}Q_r)\), the first descending coefficients give
\[
b_2-b_1^2=\frac{3049}{157339},\qquad
\det(b_{i+j})_{0\le i,j\le2}=-\frac{32894448}{86278256701}.
\]
If \(U\le2\), multiplying \(T\) by the missing-root polynomial gives \((Y^n+1)V\) with \(\deg V=U-1\). Hence the descending coefficients before index \(n\) satisfy a recurrence of order at most two, forcing the determinant to vanish. For \(p\ge11\) in this family, the only prime where that determinant vanishes is \(685301\). There the adjacent minor with columns \(0,1,3\) is **279460 modulo \(685301\)**, again excluding two holes.

**Linear bound.** Put \(m=2k+1\), \(y=P_m\), \(v=P_{m-1}\), and \(\delta=3(1-x^2)d/dx\). Bonnet’s recurrence and the Legendre derivative identity give
\[
P_{m+1}=2v-xy,\qquad \delta y=2xy-2v,\qquad \delta v=2y-2xv.
\]
Let \(G\) be the monic normalization of \(yv(2v-xy)\) and \(R=G/(1+x^{p-1})\). To reproduce the operator calculation, expand \(\delta^j[yv(2v-xy)]\), \(0\le j\le4\), in the cubic basis \((y^3,y^2v,yv^2,v^3)\). Take the signed maximal minors of the resulting matrix, remove their common factor, and normalize the \(\delta^4\) coefficient to \(-(4x^2-1)(x^2-7)\). Dividing the resulting operator by \(x^2-1\) gives an annihilator \(L\) of \(G\) with polynomial derivative coefficients and degree shift six. Exact expansion at infinity gives
\[
R=x^{-1}+\frac{38}{91}x^{-3}+O(x^{-5}),\qquad
L(R)=\frac{341136}{91}x^3+O(x).
\]
The only family prime where this leading coefficient vanishes is \(23\); direct evaluation there gives \(U=10\), with only \(c=22\) hit.

At every other family prime, \(L(R)\ne0\). Since \(G=R+x^p(R/x)\) and \(R/x\) is regular at zero, \(L(R)=-x^pL(R/x)\) vanishes to order at least \(p\) there. Its reduced denominator has degree at most \(10U\): \(R\) has two simple poles per missed nonresidue, and four derivatives raise each pole order to at most five. Its numerator therefore has degree at most \(10U+3\), proving the bound.

At the exceptional determinant prime there is also a **full-row survivor certificate**, not just a three-row obstruction: for \(p=685301\), \(n=342650\), and \(c=10\), Bonnet’s recurrence gives
\[
10^n\equiv-1,\qquad \prod_{r=0}^{n}Q_r(10)\equiv324565\pmod{685301}.
\]
Thus this prime satisfies Conjecture 1.7. The family calculation does not settle the conjecture in general.
