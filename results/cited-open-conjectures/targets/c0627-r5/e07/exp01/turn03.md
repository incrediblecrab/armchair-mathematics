REPORT:

**No counterexample.** The switch construction succeeds for every \(q=4\) zero-total packet branch with \(P=2r\), intrinsic rank \(r\), and \(t=\dim_{\mathbf F_2}(2H)<r\). Together with the cases in the research log, this excludes \(P=2r\) at \(q=4\) for every \(k\ge r\). It does not settle Conjecture 1.1.

**Augmentation preserves the doubled span.** In a crossing augmentation, let \(W_0\) span the untouched differences. The two new differences lie outside the old span \(W\), and their sum equals the removed difference modulo \(W_0\). Thus their span together with \(W_0\) **contains** \(W\), so its image under the linear doubling map \(H/2H\to 2H\) contains the old doubled span. All 24 normalized crossings and 384 induced-map checks passed. Apply augmentation first in \(2H\) to reach rank \(t\), then in \(H/2H\) to reach rank \(r-1\); at least four packets remain unmatched before each augmentation.

After matching the last two packets, the zero total gives the unique relation using all \(r\) differences. Removing two opposite-side pairs leaves \(Q=H/K\) of rank two. The doubled differences span \(2H\) and sum to zero, so the two removed doubles agree in \(Q\) and span \(2Q\). The removed directions therefore agree up to sign in \(Q\); call their common oriented value \(x\). The cross-pair direction lies outside \(\langle x\rangle\).

| \(Q\) | Ordered endpoint configurations | Fixed switch length | Switch witnesses per target |
|---|---:|---:|---:|
| \(C_2\times C_2\) | 24 | 2 | 1 |
| \(C_4\times C_2\) | 256 | 4 | 1 or 3 |

Every target was reached without reserving more than three copies of any endpoint. In the second row, 128 configurations required reversing the second pair.

**The complement fill works for arbitrary extras.** The untouched differences, followed by \(x\) lifted to \(H\) and the cross direction, form a basis modulo \(2H\). Their relative orders are therefore 2 or 4 and multiply to \(|H|=2^{r+t}\); exactly \(t\) are 4. The resulting \(m=r+2t\) switches reach every quotient target and then correct its lift in \(K\). Since \(H[2]=2G\), we have \(G/H\cong C_2^{r-t}\). Strip quotient-zero subsequences from all extras, retaining \(c\le r-t\) terms with the original extra sum modulo \(H\). The required filler is
\[
B-m-c=2(r-t)-c,
\]
while \(6r-2m=4(r-t)\) packet copies remain unreserved. Fix the filler first, then switch to hit the **full** \(\sigma(S)\). This gives a \(3r\)-term complement, hence \(N_{4k}(S)>0\).

As an independent indexed check, at \(r=4,k=5\) I tripled the endpoints of \((0,e_1),(0,e_2),(0,e_1+2e_3),(2e_4,-e_2+2e_3+2e_4)\). I tested all 1,107 ways to append eight extras of multiplicity at most two from \((\{e_3,e_4\}+\{0,e_1,e_2\})\cup\{e_3+e_4,e_1+e_2+e_3+e_4\}\). Both quotient lifts produced a complement in every case; the unrestricted indexed \(N_{20}\) had exact minimum **551,303** and maximum **1,277,802**.
