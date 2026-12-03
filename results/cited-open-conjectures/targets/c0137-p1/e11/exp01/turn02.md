REPORT:

**No counterexample. Every one of the 34,318 distinct equal-totient pairs with \(342\le D<2048\) was excluded by the exact integer test; zero sums required factorization.** The large-\(D\) bound excludes all \(D\ge2048\). Together with the logged verification for \(D<342\), this establishes the stated nonreciprocal-sextic hypothesis for both constant terms. It does not establish Nicol’s full conjecture.

**Finite certificate.** The totient sieve found 3,317 orders in 442 groups, with largest order 9,240. The search through \(6\cdot2047\) is exhaustive: six distinct prime factors would force \(D\ge5760\), and \(t/\varphi(t)\le\omega(t)+1\). For each order I computed the squared coefficient norm of \(B_t=(x^t-1)/\Phi_t\) by the Möbius product. For each pair, with \(L=\operatorname{lcm}(n,m)\) and \(C=\max(\|B_n\|_2^2,\|B_m\|_2^2)\), I compared \(R=L^{30}C^{15}\) against \(2^{2D}\) using integers. The **smallest** value of \(2D-\lceil\log_2 R\rceil\) was **40**, attained at
\[
(D,n,m,L,C)=(360,427,1254,535458,148).
\]
Thus even this pair satisfies \(535458^{30}148^{15}\le 2^{680}<2^{720}\).

The test excludes a factor, not merely a numerical root candidate. At each root of a putative \(F\), reciprocity and primitive-root separation give the common folded cyclotomic value at least \(2/(LA)\). Multiplication over the six roots and the resultant bound \(64\) give \(M(F)^D\le(LA)^6\). Parseval gives \(A^2\le C\), whereas Smyth’s bound gives \(M(F)>33/25>2^{2/5}\). Such a factor would therefore require the **strict reverse** inequality \(2^{2D}<R\).

**Infinite-range certificate.** For an interval with \(\omega(t)\le k\), put \(b=2^{k-2}\). The logged derivative bound gives \(LA\le U(D)=4((k+1)D)^{b+2}/4^b\). The exact endpoint checks were:

| \(D\) interval | \(k\) | \(\lceil\log_2 U(D_{\min})\rceil\) | \(D_{\min}-15\lceil\log_2 U(D_{\min})\rceil\) |
|---|---:|---:|---:|
| \([2048,5760)\) | 5 | 122 | 218 |
| \([5760,92160)\) | 6 | 246 | 2070 |
| \([92160,2^{19})\) | 7 | 601 | 83145 |

In each row, \((1+1/D_{\min})^{15(b+2)}<2\) by integer comparison, so \(U(D)^{15}<2^D\) persists throughout the interval. For \(D\ge2^{19}\), set \(s=D^{1/3}>80\). The bounds \(t\le2D^2\le2^s\) and \(2^{\omega(t)-2}\le2s\) give \(\log_2(LA)\le2s+2+2s^2\). At \(s=80\), the exact margin \(s^3-15(2s+2+2s^2)\) is \(317570\), and the ratio of the subtracted term to \(s^3\) decreases thereafter. Hence \(15\log_2(LA)<D\) throughout the tail.

Below \(D=342\), the previously checked non-cyclotomic parts were \(2\) or irreducible. Since an equal-degree sum is reciprocal, a nonreciprocal sextic would bring its distinct reciprocal factor with it, contradicting either outcome. Thus this route to a counterexample is closed.
