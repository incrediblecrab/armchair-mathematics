REPORT:
**No negative linear coefficient is possible for any of the three cores, for any arm lengths \(E\ge1\) and \(N\ge0\).** Exact root isolation found no interior root of \(H\) in any case. Swapping the two block lengths changed the polynomial but not its sign.

The table gives an exact certificate for each core. Read \(c=(c_0,\ldots,c_k)\) as
\[
H(u)=u^a(1-u)^b\sum_{i=0}^k c_i\,u^i(1-u)^{k-i}.
\]

| Core | Cells | \((a,b)\) | \(c\), in ascending index order | Unarmed \([t]F\) |
|---|---:|---|---|---:|
| Rank cut, blocks \((2,3)\) | 47 | \((8,6)\) | \((1,21,815,130,46,10,1)\) | \(32359/116396280\) |
| Rank cut, blocks \((3,2)\) | 43 | \((8,5)\) | \((1,14,612,220,121,45,10,1)\) | \(7291/23279256\) |
| \((13,12,11,9,8,7,6,5,4,3,2)/(7,3,2)\) | 68 | \((10,9)\) | \((1,512,3417,142,22,2)\) | \(274649/4461857400\) |

I computed \(H\) from the row-and-column order ideals using the specified forward differences. As a check, integrating each \(H\) without an arm gave the same unarmed linear coefficient as the alternating strict-chain sum.

Every listed \(c_i\) is positive, so \(H(u)>0\) throughout \(0<u<1\). In particular, the exact linear coefficient after attachment is
\[
[t]F_{\rm arm}
=\sum_{i=0}^{k}c_i\,
\frac{(N+a+i)!\,(E+b+k-i)!}{(N+E+a+b+k+1)!}>0.
\]
Thus the proposed arm-length search is ruled out for the **linear term** on these cores, not merely unsuccessful over a finite grid. This supports nonnegativity but does not settle higher coefficients or the general conjecture.
