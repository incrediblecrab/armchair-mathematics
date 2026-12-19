I don’t know an explicit counterexample. The classical results below give exact tests for all three hypotheses and one reason to favor the conjecture in the third regime: **for fixed short-block size \(m\) and fixed deficit \(d\ge1\), the full coefficient difference is eventually positive as \(n\) grows.** That does not settle its sign near the proposed crossover.

1. **Odd diagonal degrees — Schensted’s correspondence and Young’s branching rule.** Write \(p_{r,k}=P_{r,k}\). RSK gives \(p_{r,k}=\sum_{\lambda\vdash r,\,\lambda_1=k}(f^\lambda)^2\), where \(f^\varnothing=1\) and \(f^\lambda\) is the sum of \(f^\mu\) over single-corner removals. For odd \(t\), the exact signed contribution of the unordered split \(a<b,\ a+b=t\), is
   \[
   p_{s-1,a}p_{s+1,b}+p_{s-1,b}p_{s+1,a}-2p_{s,a}p_{s,b}.
   \]
   Sum over **all** splits, including \(b=s+1\) when present: that split can contribute to the shifted product even though it is absent from \(P_s^2\). The identity \(\sum_k p_{r,k}=r!\) provides an independent check on every row.

2. **Competing lower-tail splits — Gessel’s determinant and Regev’s strip asymptotics.** For \(U_k(r)=\sum_{i\le k}p_{r,i}\), Gessel’s 1990 determinant is
   \[
   \sum_{r\ge0}U_k(r)\frac{z^{2r}}{(r!)^2}
   =\det\!\big[I_{i-j}(2z)\big]_{i,j=1}^{k}.
   \]
   In the basis \(z^\ell/\ell!\), the entries are integers and the determinant coefficient at \(2r\) is \(\binom{2r}{r}U_k(r)\). Thus width 22 and degree 322 suffice for **every** split in the proposed scan, by taking adjacent width differences. Regev’s 1981 fixed-width asymptotic gives a useful correction to the crossover prediction: \(p_{r,k}\sim C_k k^{2r}r^{-(k^2-1)/2}\). At the proposed exponential balance, with \(b=a+3\) and \(n\) rounded to the nearest integer, the ratio
   \[
   \frac{p_{m,a+1}p_{n,b-1}}{p_{m,a}p_{n,b}}
   \]
   is still of order \(m^2\), not order one. The predicted switch therefore moves toward **larger \(n\)** by order \(\log m\). This helps locate the switch; it says nothing about the sign of the full difference there.

3. **Short-block crossover — the Frame–Robinson–Thrall hook-length formula.** For \(\mu\vdash j\) of length \(\ell\) and \(r\ge2j\), the dimension formula rearranges to
   \[
   f^{(r-j,\mu)}
   =\frac{f^\mu}{j!}\,r^{\underline{j-\ell}}
     \prod_{i=1}^{\ell}(r-j-\mu_i+i),
   \]
   where the underline denotes a falling factorial. Squaring and summing gives \(H(r,j)\) directly as a polynomial of degree \(2j\) with leading coefficient \(1/j!\); no interpolation assumption is needed. Consequently, for \(n\ge2d\), the full difference at \(t=m+n-d\) is a polynomial in \(n\). Its deficit-zero short-block term is \(H(n+1,d)-H(n,d)\); every other term has degree at most \(2d-2\). The full difference therefore has leading term **\(2n^{2d-1}/(d-1)!\)**. This proves eventual positivity for each fixed \((m,d)\), while leaving the finite crossover band open.

None of these results supplies an \((m,n,t,A,B)\) with \(A<B\). A negative mirrored pair or a reversal of the two largest splits is not such a certificate.
