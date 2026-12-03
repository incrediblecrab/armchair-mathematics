REPORT:

**The degree-eight majorant hypothesis is true.** The exact certificate gives \(s^+(G)\le 9n^2/16\) for every \(K_5\)-free graph, proving (3) for \(\omega(G)=4\). No counterexample was found. Together with the earlier results for \(\omega\le3\), the first unresolved clique number in this investigation is \(5\).

The certified polynomial is \(p(y)=y^2(y+1)^2h(y)\), where
\[
h(y)=\frac1{16}+\frac{y-3}{10^{11}}
\left(-31252446936+9095441148y+4475213751y^2-1498053813y^3\right).
\]
Turn 16 verified rational sum-of-squares identities for \(h\) on \([-2,0]\) and for the polynomial \(g=((1+y)^2h-1)/(3-y)\) on \([0,3]\). An exact Bernstein check also gave strictly positive coefficients for both, with minimum \(305867/12500000000\). Thus \(p(y)\ge\max(y,0)^2\) throughout \([-2,3]\), which contains the spectrum of \(4A/n\) by Wilf’s bound and \(\lambda_{\min}(A)\ge-n/2\).

**Exact trace certificate.** Turn 18 is the standalone reconstruction and replay for this polynomial. For an eight-slot graph \(H\), let \(d_k(H)\) be the fraction of ordered distinct \(k\)-tuples containing the cycle edges, with \(d_2\) the edge density. Writing \(p_k=[y^k]p\), the replay evaluated
\[
R(H)=9-\sum_{k=2}^8 4^k p_kd_k(H)-\sum_\beta\Gamma_\beta(H)
\]
using 164 positive-semidefinite flag Gram blocks. The integer Gram factors had denominator \(16384\); all 14 rational correction weights were positive. Of the **11,416** unlabeled \(K_5\)-free hosts, exactly **15** had zero residual—the complete multipartite types—and **11,401** had positive residual. An independent evaluation on all **122,917** seven-vertex-atlas extensions agreed exactly. The minimum positive residual was
\[
\frac{6808836005300361}{367001600000000000},
\]
attained at extension mask `31457280`.

Sampling the eight slots independently **with replacement** gives \(\mathbb E[d_k(H)]=\operatorname{tr}(A^k)/n^k\). Conditional on the sampled roots, the two private flag halves are independent, so each expected Gram term is nonnegative, even when sampled vertices coincide. Consequently
\[
\frac{16s^+(G)}{n^2}\le \operatorname{tr}p(4A/n)\le9.
\]

The bound is sharp. Equality forces every positive scaled eigenvalue to be \(3\) and every negative one to be \(-1\), by strict positivity of \(g\) and \(h\). The squared positive sum and zero trace then give one \(3\) and three \(-1\)’s, hence \(2m=3n^2/4\). Turán equality identifies precisely the complete four-partite graphs with equal part sizes.
