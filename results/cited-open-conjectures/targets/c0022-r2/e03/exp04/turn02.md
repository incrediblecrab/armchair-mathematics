REPORT:

**No Hermitian forms graph is a counterexample.** For every prime power \(q\) and every \(d\ge2\), the scores \(T_i=i^2(1-u_1)/(1-u_i)\) satisfy \(T_{i+1}>\frac{i+1}{i}T_i\) for \(1\le i<d\). Thus \(d\) is the unique maximizer. This excludes the entire family, not the general conjecture.

**Exact certificate.** Take the Hermitian \(d\times d\) matrices over \(\mathbb F_{q^2}\), adjacent when their difference has rank one. Put \(M=q^{2d}\) and \(x_i=(-q)^{-i}\). Summing a rank-\(j\) character over the rank-one matrices gives \(\lambda_j=(Mx_j-1)/(q+1)\): in the sum over vectors \(v\) representing \(vv^*\), each nondegenerate coordinate contributes \(-q\), each radical coordinate contributes \(q^2\), and each rank-one matrix occurs \(q+1\) times after omitting \(v=0\). Hence \(k=\lambda_0\) and the second-largest eigenvalue is \(\theta_1=\lambda_2\).

With \(b_i=(M-q^{2i})/(q+1)\) and \(c_i=q^{i-1}(q^i-(-1)^i)/(q+1)\), exact symbolic substitution in recurrence (7) gave zero residual, including the initial-value checks, for
\[
1-u_i(\theta_1)=\frac{M^2}{(M-1)(M-q^2)}f_i,\qquad
f_i=1-x_i^2-\frac{q(q-1)}M(1-x_i).
\]
Thus \(T_i=i^2f_1/f_i\). For \(1\le i<d\), use \(M\ge q^{2i+2}\) and \(1-x_i\le1+1/q\) to obtain
\[
1-f_i\le (2-q^{-2})q^{-2i}<2\cdot4^{-i}\le\frac1{i+1}.
\]
Consequently \(f_i>i/(i+1)\), whereas \(f_{i+1}<1\), even at \(i+1=d\). This proves the claimed strict score ratio.

The exact rational sweep agreed in **7,800 adjacent comparisons across 390 graphs**. At \((q,d)=(2,5)\), \(\theta_1=85\) and \((T_3,T_4,T_5)=(1020/149,2176/181,6800/363)\). The symbolic tail check also confirmed the proposed trend: writing \(x=(-q)^{-d}\), the final drop fraction is \(z=(q^2-1)x^2/[(1-x)(1-(q-1)x)]\), and \(R=q^2(1-x)/(1+qx)\). At fixed \(q\), \(z\sim(q^2-1)q^{-2d}\) and \(R\to q^2\).
