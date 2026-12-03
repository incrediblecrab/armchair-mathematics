REPORT:
**All 14 Schur coefficients vanish identically.** Each has \(C(1)=C(2)=0\), and exact polynomial reconstruction gives \(C(q)=0\). The proposed hypothesis is false; these cases are consistent with Haglund’s conjecture and supply no counterexample.

For each of \(\mu=(5,4,2,1)\) and \(\mu=(5,4,3,1)\), writing \(n=|\mu|\), monic Gram–Schmidt from (2.1) gave exactly the following zeros among \(\lambda\le\mu\). The normalization from (1.1) used cell factors \(e\) at \(q=1\) and \(2^e-1\) at \(q=2\), where \(e=\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)\).

| \(k\) | All \(\lambda\) with \(C(1)=0\) | Count per \(\mu\) |
|---|---|---:|
| 3 | \((r,1^{n-r})\) for \(1\le r\le5\), and \((2,2,1^{n-4})\) | 6 |
| 4 | \((1^n)\) | 1 |
| 5 | None | 0 |

**Certificate of identical vanishing.** For each of the 14 triples, the computation reconstructed the integer numerator \(B(q)=(1-q)^nC(q)\) modulo \(p=2^{127}-1\). Formula (2.5) gives the degree bound
\[
D=\sum_i\binom{\mu_i}{2}+k\left(n+\sum_i(i-1)\mu_i\right).
\]
For \(k=3,4\), the bounds were respectively \(86,109\) for the first shape and \(97,123\) for the second. Every numerator evaluated to zero at \(D+1\) distinct nonsingular field points, so every coefficient was zero modulo \(p\). This certifies zero **over the integers**: Schur coefficient extraction by the \(n\)-variable alternant uses at most \(n!\) signed terms, and (2.5) has at most \((2n)^n\) signed superfillings in those variables. Thus every coefficient of \(B\) has absolute value at most \(n!(2n)^n<p/2\) for both sizes.
