REPORT:

**F21 is ruled out.** For every prime power \(q\), every \(k\ge3\), and every \(\ell\ge5\), the complementary-cap matroid has **five distinct negative dual Chow zeros**. There are no exceptional dimensions on any ray. This supports Conjecture 7.3 for this family, not for matroids in general.

Write \(H^*(x)=(1+x)^5G(x/(1+x)^2)\), where \(G(t)=A+Bt+Ct^2\). The decisive finding was a **single separator** valid throughout the family:
\[
S=-4G(-q/2)=2qB-4A-q^2C>0.
\]
Since \(A,C>0\), one root of \(G\) lies below \(-q/2\) and the other lies between \(-q/2\) and \(0\). Each gives two distinct negative reciprocal roots of \(H^*\); the fifth root is \(-1\).

**Exact family-wide certificate.** I counted flags by flat type and applied Theorem 4.9, independently checking the result against the augmented recursion. With \(z=q-2\), I expanded
\[
S=\sum_{i,j=0}^{5} P_{ij}(z)
 {k-3\brack i}_q{\ell-5\brack j}_q.
\]
The 36 polynomials \(P_{ij}\) have **1,836 nonzero integer coefficients, all positive**. The smallest is \(1\), and \(P_{00}(0)=386856800\), proving strict positivity even at the boundary. The corresponding expansions of \(A,B,C\) also had no negative coefficients and had positive constants at the origin.

To reproduce the certificate, an ordinary flat of type \((i,j,h)\) has projection dimensions \(u=i+h,\ v=j+h\) and multiplicity
\[
{k\brack u}_q{\ell\brack v}_q{u\brack h}_q{v\brack h}_q
|\mathrm{GL}_h(q)|.
\]
Its lower interval is the full subspace lattice. Saturated proper flats in a flag contain the same whole block and are nested on the other side. Thus the flag counts use Gaussian indices at most five in each dimension. In particular, the \(P_{ij}\) can also be recovered by unit-triangular substitution at \(k=3,\ldots,8\) and \(\ell=5,\ldots,10\).

**Base case \((k,\ell)=(3,5)\).** The exact discriminant \(B^2-4AC\) is \(q^{12}\) times the polynomial with ascending coefficient list
```text
[1,2,3,10,21,44,80,124,176,204,170,-10,-384,-1010,-1808,
 -2632,-3176,-3118,-2192,-332,2253,5160,7838,9812,10755,
 10610,9530,7842,5921,4094,2585,1476,752,332,120,32,4]
```
At \(q=2\), \((A,B,C)=(82083840,402374208,223576168)\) and \(B^2-4AC=88497041655926784\). Nor does the binary family approach a repeated gamma root as both dimensions grow: the normalized discriminant \((B^2-4AC)/(4AC)\) tends to \(12497/10304>0\).
