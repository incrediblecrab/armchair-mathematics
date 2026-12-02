REPORT:

No counterexample: in all **13,002 pairs** with \(m\in\{15,21,33,35,55,77\}\) and prime \(503\le p\le20000\), the only reversal candidate satisfying \(HH^*=FF^*\) was \(H=F\). The non-cyclotomic part of \(\Phi_p+\Phi_m\) is irreducible over \(\mathbb Q\) in every case. The general conjecture remains unresolved.

The exact search stopped at the following depths. The last row gives the coefficient square-sum of each surviving prefix, counting coefficients from both ends.

| \(m\) | 15 | 21 | 33 | 35 | 55 | 77 |
|---|---:|---:|---:|---:|---:|---:|
| Stopping depth \(J\) | 26 | 26 | 38 | 45 | 62 | 86 |
| Surviving square-sums | 18, 22 | 18, 22 | 18, 22 | 22 | 22 | 22 |

To reproduce the certificate, put \(A=(1+x^a)(1+x^b)\), \(B=A+(1+x^m)(1+x)^2\), and \(D=p+a+b\). Start with \(L=2,R=1\), recording coefficients inward from the constant and leading ends. At depth \(j\), enumerate all \(u,v\in\{-1,0,1,2\}\) satisfying
\[
u+2v=[x^j](BA-LR),
\]
then append \(ux^j\) to \(L\) and \(vx^j\) to \(R\). If \(e\) exceptional coefficients (\(-1\) or \(2\), excluding \(h_0\)) have been used and the square-sum is \(q\), discard states with \(e>2\) or \(q+(2-e)>22\).

At the tabulated depth, **every survivor satisfied \(LR=BA\) exactly** and had used at least one exception. A first later nonzero pair would therefore have to satisfy \(u+2v=0\). Its only nonzero solution is \((2,-1)\), which requires *two* remaining exceptions. Thus all unfilled coefficients are zero. The square-sum-18 branches fail the required lag-zero autocorrelation \(22\); the square-sum-22 branch is always \((L,R)=(B,A)\), giving \(H=F\).

This also rules out the hypothesis for **every prime \(p\ge157\)** for these six \(m\), not just the sampled range: in each column \(D>2\max(J,m+2)\), so the inward autocorrelations through the midpoint are exactly the coefficients of \(BA\). A split after cyclotomic stripping would, by unequal totients and Lemma 3.1, supply a monic nonreciprocal factor of constant \(1\). Reversing it would produce precisely the \(H\ne F\) excluded above; substituting \(x\mapsto -x\) transfers the conclusion from \(\Phi_{2p}+\Phi_{2m}\) to \(\Phi_p+\Phi_m\).
