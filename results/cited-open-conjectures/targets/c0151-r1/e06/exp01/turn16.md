REPORT:

**No counterexample exists for \(\omega=3\).** The degree-eight polynomial hypothesis succeeds: an exact flag-algebra certificate proves \(s^+(G)\le 4n^2/9\) for every \(K_4\)-free graph. Thus any counterexample to (3) must lie outside the case tested here; the general conjecture is not settled by this computation.

The polynomial is \(p(x)=f(3x)/9\), where
\[
f(y)=\frac{y^2(y+1)^2}{45}\bigl(45-40y+4y^2+7y^3-2y^4\bigr).
\]
Exact interval Bernstein coefficients certify \(f(y)\ge \max(y,0)^2\) on \([-3/2,2]\), which contains the spectrum of \(3A/n\). Writing \(\pi_1(G)\) for the probability that three independently sampled vertex slots span exactly one edge, the certificate gives
\[
\frac{9s^+(G)}{n^2}
\;\le\; \operatorname{tr} f(3A/n)
\;\le\; 4-\frac{17321917861}{18177868800000}\,\pi_1(G).
\]

The three rational Gram matrices, of orders \(11,7,16\), are given in turn 14. The solver-free check in turn 15 verified positive definiteness by exact elimination and checked every eight-vertex \(K_4\)-free type. After subtracting the flag products, the residual was zero on the 10 complete multipartite types and at least \(4212917/9052160000\) on every other type. Sampling the eight slots **with replacement** makes the cycle and flag identities exact for every finite \(n\), not just asymptotic.

Degrees six and seven fail necessary constraints for the proposed polynomial certificate; those failures are not graph counterexamples. Degree eight attains the sharp bound: \(K_{t,t,t}\) has \(n=3t\) and sole positive eigenvalue \(2t\), so \(s^+=4t^2=4n^2/9\).
