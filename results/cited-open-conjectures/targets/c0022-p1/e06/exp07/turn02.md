REPORT:

No counterexample survived. The character-integrality sieve excludes **every unrestricted binary quotient \(C_s\) with \(s\ge1\) and \(m-s\ge5\)**, not just the proposed seeds. It also excludes every nonzero proper coefficient restriction \(H\) for \(m\ge6\). These quotients fail distance-regularity before any distortion scores need comparison.

The exact scan through \(m=128\) tested 7,626 unrestricted parameter pairs. All passed at shell 1; all failed at shell 2. The obstruction is that the \(\theta_1\)-eigenspace is spanned by \(M\) binary characters. By the projector expansion (6), distance-regularity would make \(M u_i(\theta_1)\) a sum of \(M\) signs at every pair at distance \(i\). In particular, it must be an integer. The exact failures at the seeds were:

| \((m,s)\) | \(M u_2(\theta_1)\) |
|---|---:|
| \((7,1)\) | \(1147435/63\) |
| \((7,2)\) | \(1013731/63\) |
| \((8,2)\) | \(41273091/127\) |
| \((8,3)\) | \(16997331/127\) |

**Why the unrestricted exclusion holds for all \(m\).** Put \(N=2^m\) and \(r=s+1\). For the quotient by \(C_s=\{\sum_{j=0}^{s-1}a_jx^{2^j}:a_j\in\mathbb F_N\}\) with rank-one steps, the least nonzero dual rank is \(r\), giving \(\theta_1=N^2/2^r-2N+1\) and \(M=(N-1){m\brack r}_2\). The rank-one neighborhood gives \(k=(N-1)^2,\ a_1=2(N-2),\ b_1=(N-2)^2\), so recurrence (7) forces
\[
M u_2=\frac{M(\theta_1^2-a_1\theta_1-k)}{k(N-2)^2}.
\]
For \(m\ne7\), Zsigmondy’s theorem supplies a prime \(p\) for which \(2\) has order \(m-1\). Write \(e=v_p(2^{m-1}-1)\). Since \(2\le r\le m-4\), the Gaussian product for \(M\) contains exactly one factor contributing \(p\), namely \(2^{m-1}-1\), so \(v_p(M)=e\). The denominator has valuation \(2e\). The remaining numerator factor contributes none: substituting \(N\equiv2\pmod p\) gives
\[
2^{2r}(\theta_1^2-a_1\theta_1-k)
\equiv16(2^r-1)(2^{r-1}-1)\not\equiv0\pmod p.
\]
Thus \(v_p(Mu_2)=-e<0\). The first two table rows exhaust the exceptional \(m=7\).

**Coefficient restrictions fail one shell earlier.** For \(C_H=\{ax+bx^2:b\in H\}\), let \(h=\dim_{\mathbb F_2}H\). The rank-two multiplicity is \(M={m\brack2}_2(2^{m-h}-1)\). Substituting \(r=2\) into \(u_1=\theta_1/k\) gives the exact reduced denominator
\[
\operatorname{den}(M u_1)=\frac{2^m-1}{2^{\gcd(m,h)}-1}>1\qquad(0<h<m).
\]
All 8,118 tested dimension pairs failed this way, including \(80661/127\) for the trace hyperplane at \(m=7\) and \(671957/17\) for \(H=\mathbb F_{16}\) at \(m=8\).

The sieve therefore closes this construction as a route to a counterexample. It does not settle the endpoint conjecture for distance-regular graphs.
