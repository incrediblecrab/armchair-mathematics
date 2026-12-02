REPORT:

No counterexample exists among the reflected bipartite antipodal double-cover arrays in the requested ranges. Of **81,634** arrays with integral layer sizes, **14,308** had an interior distance strictly beating both endpoints, but **none can be realized by a distance-regular graph**. This rules out the hypothesis in the searched range, not the conjecture in general.

I isolated \(\theta_1\) as the largest root of the reversal-odd layer block and used rational bounds in the cosine recurrence to certify both endpoint comparisons at **452,497** interior indices. Of the 14,308 formally winning arrays, 14,306 had nonintegral \(m_1=|X|/\sum_i k_i u_i(\theta_1)^2\). The diameter-15, valency-30 survivor had integral \(m_1\), but \(1{,}809{,}324<m_2<1{,}809{,}325\) and a negative Krein parameter.

The **only** formally winning array with all multiplicities integral also passed Krein nonnegativity. It has \(d=11,\ k=17\), inward counts
\[
(c_1,\ldots,c_{11})=(1,1,2,2,3,14,15,15,16,16,17),
\qquad c_0=0,\quad b_i=17-c_i.
\]
At \(\theta_1=9\), the scores from (2) are \(R_9=216/7,\ R_{10}=400/13,\ R_{11}=484/17\), so distance 9 strictly beats both endpoints. **The obstruction is \(p_{44}^{4}=5537/2\): it must count vertices.** To reproduce it, form the layer matrix \(L\) with upper diagonal \(b_i\), lower diagonal \(c_i\), and zero diagonal. Recurrence (5) gives \(v_4(t)=(t^4-65t^2+544)/4\); then \((v_4(L))_{4,4}=5537/2\), numbering layers from zero.

For this reflected class, the exclusion at **diameters 9 and 10 holds for every valency**. Only \(i=d-2\) can beat \(d\), and the ratio \((1+x)/(1+u_2)\) needed to beat \(d-1\) decreases with \(k\) at fixed \(x=\theta_1/k\). At the first valencies beyond the exhaustive searches, \(k=11\) and \(17\) respectively, the required quadratics have positive leading coefficients and discriminants \(-2076\) and \(-3452\). For diameters 11–16, the computational exclusion is through \(k=32\).
