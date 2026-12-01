REPORT:

**F18 is ruled out.** Every matroid in this nested-cap family has five distinct, strictly negative dual Chow zeros. The computation covers all integers \(a\ge4,\ b,c\ge3\), even without the restriction \(a+b+c\ge20\).

Write \(H^*(x)=(1+x)^5G(x/(1+x)^2)\), where \(G(t)=p+qt+rt^2\). I computed \(p,q,r\) by counting chains of flat types with binomial multiplicities and applying Theorem 4.9 to the resulting flag \(h\)-vector. The key exact bound is
\[
D=q^2-4pr>504p^2.
\]
To certify it, set \(R=13q-r-295p\). In the basis \(\binom{a-4}{i}\binom{b-3}{j}\binom{c-3}{k}\), all coefficients of \(p,q,r\) are nonnegative, with constant terms \(42,1466,2933\), respectively. The coefficients of \(R\) are below, listed by increasing \(k\); omitted entries are zero.

| \(j\) | \(i=0\) | \(i=1\) |
|---|---|---|
| 0 | 3735, 5179, 3482, 1152, 157 | 652, 775, 398, 74 |
| 1 | 2392, 2610, 1152, 157 | 274, 248, 74 |
| 2 | 573, 522, 157 | 18, 9 |
| 3 | 18, 9 | — |

Thus \(R\ge3735\), and the bound follows from the identity
\[
D-504p^2=(q-26p)^2+4pR.
\]
Both roots \(t\) of \(G\) are therefore distinct and negative. Each gives two negative reciprocal roots of \(H^*\), since \(x/(1+x)^2=t\) is equivalent to \(x+x^{-1}=1/t-2<-2\). The fifth root is \(-1\).

For example, at \((a,b,c)=(14,3,3)\), the exact polynomial is
\[
162+6036x+27191x^2+27191x^3+6036x^4+162x^5,
\qquad D=20{,}900{,}412.
\]
The bound is sharp as an infimum: for fixed \(a,b\), the coefficient of \(\binom c5\) in \((p,q,r)\) is \((1,26,43)\), so \(D/p^2\to504\) as \(c\to\infty\). Even in that limit the two gamma roots do not collide. This supports Conjecture 7.3 for the full F18 family, not for matroids in general.
