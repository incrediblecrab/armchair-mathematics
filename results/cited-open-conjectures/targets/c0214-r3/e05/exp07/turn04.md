REPORT:

No counterexample. **Peeling either extremum strictly increases the linear coefficient, and peeling the second increases it by exactly the same amount.** The linear coefficient is positive throughout the proposed family, not just at the seed. Higher degrees were checked computationally: all **157,764 positive-degree coefficients** were strictly positive across 384 parameter triples and their three polynomials. This covers every admissible triple through \(b=22\), up to exchanging \(h,p\), and 12 further triples at \(b=25,30,36\).

For the seed \((b,h,p)=(13,3,5)\), the strict-chain histogram gave:

| Deletion | Degree | \(F(2)\) | \([t]F\) |
|---|---:|---:|---:|
| Neither | 70 | 7007 | \(15349/239028075\) |
| Minimum | 69 | 7006 | \(1719121/26771144400\) |
| Both | 68 | **7005** | \(859577/13385572200\) |

The last row is for \((13,12,11,10,9,8,7,5)/(4,2,1)\). Each peel adds \(1/811246800\). The smallest two-end linear coefficient tested occurred at \((36,2,3)\): it was \(224884487766751/52132402370014140958023240\), still positive.

**Exact linear-term certificate.** Put \(D=b-1\), \(B(u,v)=u!v!/(u+v+1)!\), and, for \(j=D-1-a\), define
\[
 A_a=\frac{a!\,j!}{D!}
 \sum_{k,l=j}^{D-1}\binom{k}{j}\binom{l}{j}B(k+1,l+1).
\]
For \(s=0,1,2\) deletions the coefficient is
\[
 [t]\nabla^sG
 =2^D B(D,D)+\sum_{a=0}^{h-1}A_a+\sum_{a=0}^{p-1}A_a
   +s\,\frac{B(D,D)}{D}.
\]
Every summand is positive. Independent strict-chain sums matched the underlying derivatives \(G'(0),G'(-1),G'(-2)\) on all 158 control triples tested through \(b=13\).

**Derivation.** The \(t-1\) intermediate threshold ideals of a filling are strict partitions with parts at most \(b\) and lengths between \(h\) and \(b-p\). Read them largest first and replace each part \(v\) by \(b+1-v\); they become the columns of a semistandard tableau. The Weyl dimension formula therefore writes \(G(t)\) as a sum over \(b\)-subsets of \(\{0,\ldots,b+t-2\}\) containing the lowest \(p\) and highest \(h\) sites. Each subset has weight its Vandermonde divided by \(\prod_{i=1}^{b-1}i!\).

Impose the required sites by inclusion–exclusion over omissions. At \(t_0=0,-1,-2\), any omission term with at most \(b-3\) sites available has zero derivative. Indeed, increasing \(t\) from \(t_0\) inserts a block of \(t-t_0\) sites between the caps. At least three new sites must be selected. For any fixed selection of old sites, the ordered Vandermonde sum on \(k\) new sites is a minor-sum Pfaffian with \(\lceil k/2\rceil\) factors per term; each factor is a one- or two-site sum vanishing at \(t=t_0\). Thus only single omissions can correct the unrestricted derivative at zero, none can correct it at \(-1\), and \(G'(-2)=0\).

For a single omitted lower site \(a\) at zero, exactly two new sites contribute to the derivative; upper omissions follow by reflection. Writing \(f(x)=\prod_{0\le i<D,\,i\ne a}(D+x-i)\) and \(H(n)=\sum_{x=0}^{n-1}f(x)\), their unnormalized sum is
\[
 \sum_{0\le x<y<t}(y-x)f(x)f(y)
 =\sum_{n=0}^{t-1}H(n)\bigl(H(t)-H(n)\bigr).
\]
The product involving \(H(t)\) has no linear term. Expand
\(H(n)=a!j!\sum_{k=j}^{D-1}\binom{k}{j}\binom{n+k}{k+1}\).
The coefficient of \(t\) in \(\sum_{n=0}^{t-1}\binom{n+r-1}{r}\binom{n+q-1}{q}\) is \(B(r,q)\) for \(r,q\ge1\), by the binomial generating function. Restoring the Vandermonde normalization gives derivative \(-A_a\), so inclusion–exclusion **adds** \(A_a\). Finally, the unrestricted staircase product \(\prod_{i\le j\le b}(t+i+j-2)/(i+j-1)\), with \(i\ge1\), has derivatives \(2^DB(D,D)\) at zero and \(-B(D,D)/D\) at \(-1\), yielding the certificate above.

The proposed negative-derivative mechanism is therefore ruled out. The higher-degree evidence also favors nonnegativity, but is finite and does not settle the conjecture.
