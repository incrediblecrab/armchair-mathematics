REPORT:

No counterexample. In all **40 slope pairs** with 3–6 pinned settings per side, the exact maximum of \(K\) was attained by a single half-scaled CHSH block. Twenty runs had \(K_{\max}<1\). The other twenty had \(K_{\max}=1\), but **every optimizer** had \(a^TRb=0\). Neither proposed perturbative mechanism worked.

The exact optima have a common formula. Choose two slopes \(p,q\) on one side and one slope \(z\) on the other. In every run, the full ray LP had optimum
\[
K_{\max}=\max_{p,q,z}
\left[1-z^2-\frac14\left(\sqrt{4+(p+q)^2}-|p-q|\right)^2\right],
\]
allowing either side to supply the pair. This is the score of the corresponding CHSH block; its cubic coefficient is \(z(p+q)/2\). Thus the block ties exactly when \(z=0\) and \(pq=-1\). Rational dual certificates checked against all rays—respectively \(3,9,45,625\) modulo negation—established that no combination scored higher for the tested slopes.

**The ties were not hiding a two-sided optimizer with nonzero cubic.** In each of the twenty tie runs the certificates gave \(K+|a^TRb|/256\le1\). The full optimal face of the ray LP was a segment between two CHSH blocks in eighteen runs and a triangle spanned by three in the other two. Each block has \(\beta_C=\|H\|_F=1\) for any unit settings: the sum and difference of its two vectors on one side are orthogonal. Their convex mixtures therefore cannot violate Eq. (20). Since the feasible polytope has finitely many vertices and the scaled finite-\(t\) objective converges coefficientwise to \(K/2\), this also excludes a projected violation for all sufficiently small \(|t|\) for each of the forty fixed slope pairs.

**Finite-\(t\) check.** The closest strict quadratic optimum used \(p=-29/60,\ q=122/60,\ z=1/60\), giving
\[
K_{\max}=-\frac{15727}{7200}+\frac{151\sqrt{2561}}{2400}<1,
\qquad a^TRb=\frac{31}{2400}.
\]
For all ten near-tie runs, I reoptimized the finite-\(t\) projected score with the free vectors aligned to their fields, using \(t=2x/(1-x^2)\) for \(x=\pm1/d\), \(d=128,64,32,16,8,4\). All **120** tests certified a strict deficit. Across them the largest certified upper endpoint was
\[
\frac{\langle\operatorname{diag}(1,t),H\rangle-\sqrt{1+t^2}}{t^2}
\;\le\;-\frac{36230145}{1099511627776}<0.
\]

The hypothesis is ruled out for these forty slope pairs. The evidence favors Eq. (20) in this perturbative search; it does not settle other slopes or the universal inequality.
