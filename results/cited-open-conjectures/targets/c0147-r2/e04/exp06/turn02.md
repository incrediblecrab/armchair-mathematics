REPORT:

No counterexample occurs in either proposed saturated family. All six requested seeds are strictly positive at every degree between their first and last nonzero coefficients. The saturation identity then rules out a negative coefficient for every admissible long-row length \(N\).

Write \(F^{(k)}_{\mu,\lambda}=[s_\lambda]J_\mu(x;q,q^k)/(1-q)^{|\mu|}\) and \([r]=1+q+\cdots+q^{r-1}\). The exact results for \(\tau=(3,2)\) are:

| \(k\) | \(\beta\) | \(F^{(k)}_{\tau,\beta}\) |
|---|---|---|
| 2 | \((2,2,1)\) | \(q[2]^3[5]^2\) |
| 3 | \((3,2)\) | \([3]^2[4][7][8]\) |
| 3 | \((3,1,1)\) | \(q[2][3]^2[7][8]\) |
| 3 | \((2,2,1)\) | \(q[2]^2[3]^2[7]^2\) |
| 3 | \((2,1,1,1)\) | \(q^2[2]^3[3][6][7]\) |
| 3 | \((1^5)\) | \(q^4[2][3][5][6]\) |

**Seed certificate.** For each \(k\), I computed the Schur Gram matrix \(M\) on the five partitions dominated by \(\tau\), using (2.1):
\[
M_{ab}=\sum_{\rho\vdash5}\frac{\chi^a(\rho)\chi^b(\rho)}{z_\rho}
\prod_{r\in\rho}\frac{1-q^r}{1-q^{kr}}.
\]
The full computed vector \(F=(F^{(k)}_{\tau,b})_b\) has the leading entry \(F_\tau=\prod_{c\in\tau}[\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)]\) required by (1.1). After clearing denominators by \(5!\prod_{j=1}^5(1-q^{kj})\), all four residuals \((MF)_a\) for \(a<\tau\) vanished identically at each \(k\). Thus triangularity and orthogonality certify the polynomials, not just a finite series prefix. The \(k=3\) column also agreed with the independent column product.

**Why this excludes every lift.** Put \(A_k=1+q+\cdots+q^{k-1}\) as a plethystic alphabet and \(E_\eta=\prod_{c\in\eta}[\operatorname{arm}(c)+1+k\operatorname{leg}(c)]\). By (2.1) and the Macdonald norm formula, \(F^{(k)}_{\eta,\lambda}/E_\eta=[P_\eta]s_\lambda[A_kX]\). For \(\lambda=(\gamma,\beta)\) at saturation, the first \(k\) rows \(\gamma\) are the unique largest subdiagram with at most \(k\) rows. Hence the highest \(y\)-term of \(s_\lambda[A_k(X+y)]\) is \(y^N s_\gamma[A_k]s_\beta[A_kX]\), with \(N=|\gamma|\). On the Macdonald side, one-variable branching gives \([y^{\eta_1}]P_\eta[X+y]=P_{(\eta_2,\eta_3,\ldots)}[X]\). These leading terms are linearly independent at each fixed width, so no width above \(N\) occurs. Comparing the \(P_\tau\) coefficient at \(y^N\) gives
\[
F^{(k)}_{(N,3,2),(\gamma,\beta)}
=[N+2k][N-1+2k][N-2+k]\,[N-3]!\;
s_\gamma(1,q,\ldots,q^{k-1})\,F^{(k)}_{\tau,\beta}.
\]
The brackets are exactly the new-row factors of \(E_{(N,3,2)}/E_\tau\), and the Schur specialization is nonnegative by the tableau definition. Increasing \(N\) therefore cannot produce a counterexample from these seeds. This supports, but does not settle, Haglund’s conjecture.
