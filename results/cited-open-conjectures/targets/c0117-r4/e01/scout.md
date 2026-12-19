**I have no counterexample.** At the proposed seed \((m,n,t)=(5,5,6)\), the two product coefficients are \(5938\) and \(5035\): the equal-width split contributes \(-292\), but the other splits contribute \(+1195\). Two classical arguments narrow the search: at fixed even degree and fixed gap, the full coefficient is eventually positive; at fixed top deficit, the entire infinite range of longer sizes admits a finite exact test.

1. **Even degrees near the diagonal — Gessel’s determinant and Schur–Weyl duality.** Write \(u_k(s)=\sum_{i\le k}P_{s,i}\). Gessel’s determinant is an exact coefficient engine; the independent check \(u_2(s)=\frac1{s+1}\binom{2s}{s}\) tests both the factorial normalization and the cap indexing. For sign information, Schur–Weyl duality and character orthogonality give \(u_k(s)=\mathbb E[X^s]\), where \(X=|\operatorname{tr}U|^2\) for Haar \(U\in U(k)\). With \(h=n-m\) and \(Y\) an independent copy of \(X\), the **cap** difference is exactly
   \[
   u_k(m-1)u_k(n+1)-u_k(m)u_k(n)
   =\tfrac12\mathbb E\!\left[(XY)^{m-1}(Y-X)(Y^{h+1}-X^{h+1})\right].
   \]
   The integrand is nonnegative. For fixed \(k\ge2,h\ge0\), the \(n\)-th root of this difference tends to \(k^4\): restrict \(X,Y\) to two separated intervals arbitrarily close to \(k^2\), each of positive Haar probability, and use \(X,Y\le k^2\) for the upper bound. Replacing the caps by exact widths introduces only terms of smaller exponential rate. Every unequal split \(i+j=2k\) likewise has rate at most \((ij)^2\le(k^2-1)^2\). Thus the equal-width split **eventually contributes positively and dominates**. This does not give a threshold clearing the proposed finite window.

2. **Off-diagonal shoulder — Schensted correspondence and Young’s branching rule.** The exact row construction in the question is appropriate. A useful way to interpret its output is to let \(p_{a,b}(t)\) be the probability that two independent uniform permutations of sizes \(a,b\) have LIS lengths summing to \(t\). Failure requires
   \[
   p_{m-1,n+1}(t)<\frac{m}{n+1}\,p_{m,n}(t),
   \]
   not merely a decrease in probability. The Baik–Deift–Johansson limit law motivates looking near the shoulder, but does not determine this comparison of individual lattice probabilities. For that window I would use the branching counts and compare integer products, without estimating a mode or a ratio from the limit law.

3. **Top deficits — the Frame–Robinson–Thrall hook-length formula and Newton differences.** For a tail \(\mu\vdash j\) of length \(r\) that fits under the first row, the hook formula gives
   \[
   f^{(s-j,\mu)}
   =\frac{f^\mu}{j!}\,s^{\underline{j-r}}
     \prod_{i=1}^{r}(s-j-\mu_i+i),
   \]
   with the underline denoting a falling factorial. Omit nonfitting tails rather than evaluating their polynomial. For \(s\ge2j\) all tails fit, and \(\sum_{\mu\vdash j}(f^\mu)^2=j!\) gives \(A_s(j)\) leading term \(s^{2j}/j!\). Consequently the proposed \(F(n)\) has degree **exactly \(2d-1\)** and leading coefficient \(2d/d!\): its \(j=0\) term is \(A_{n+1}(d)-A_n(d)\), and every other term has degree at most \(2d-2\). This avoids real-root isolation. Starting at \(N=\max(m,2d)\), advance an integer \(B\) until every forward difference \(\Delta^rF(B)\), \(0\le r\le2d-1\), is nonnegative. This must terminate because each difference has positive leading coefficient. Newton’s formula then certifies \(F(B+z)=\sum_r\binom zr\Delta^rF(B)\ge0\) for every integer \(z\ge0\). Checking \(m\le n<B\) directly completes that family’s exact test; I have not computed those finite checks.
