REPORT:

**Spreading terminal children does not give a counterexample: \(\rho(C)<\rho(T)\) throughout the proposed family.** All 3,131 exact comparisons had this sign: 2,894 at \(h=2\), and 79 each at \(h=3,4,8\). An edge-counting argument extends the result to every admissible parameter, but not to arbitrary trees.

**Exact certificate.** Take \((b,h,u,v)=(4,2,3,2)\). Give each endpoint of the central edge four children. Their respective leaf counts are \((3,3,3,3\mid2,2,2,2)\) in \(T\) and \((4,4,4,4\mid4,0,0,0)\) in \(C\). Both have \(n=30\) and \(\Delta=5\). Group each side by endpoint, children, and leaves; on the second side of \(C\), use endpoint, extended child, its leaves, then unextended children. The shortest-path distance row-sum quotients give
\[
\begin{aligned}
x_C&=(7,9,12,8,10,13,11), &103x_C-Q_Cx_C&=(51,33,28,22,14,11,15),\\
x_T&=(11,15,20,12,16,21), &Q_Tx_T-103x_T&=(51,44,44,15,42,40).
\end{aligned}
\]
Lifting these positive vectors to their cells certifies **\(\rho(C)<103<\rho(T)\)**.

**Why the sign cannot reverse.** Let \(B\) be the common tree before the terminal children are added, and put \(t=\rho(C)\). Give each backbone vertex \(z\) weight \(x_z\), and split mass \(a_p\) equally among the \(m_p\) added children of each terminal parent \(p\). Normalize the resulting vector \(w\) to have total mass one. For each backbone edge \(e\), let \(s_e\) be the mass on a fixed side of its cut, including attached leaves. Counting each pair’s distance one edge at a time gives
\[
w^\top(D-tI)w
=2\sum_{e\in E(B)}s_e(1-s_e)-t\sum_{z\in B}x_z^2
 +2\sum_p a_p-(t+2)\sum_p\frac{a_p^2}{m_p},
\]
with \(0^2/0=0\) for an empty cell. The right side is jointly concave in the masses and child counts: each \(s_e\) is linear in the masses, and \(a^2/m\) is convex.

Put \(r=u+v-b\). Uniformly permuting the branches of \(C\) gives mean child counts per terminal parent \((b,r)\); swapping sides gives \((r,b)\). Mix these orientations with first probability \((u-r)/(b-r)\). The mean counts are exactly \((u,v)\). Use the normalized Perron weights in each packed copy, so the displayed expression is zero in every copy. The averaged masses, split among the children of \(T\), therefore give a trial vector with value at least zero.

The inequality is **strict**: swapping an extended branch with an unextended one either changes a backbone weight \(x_z\), or leaves all backbone weights unchanged and changes the branch-cut mass \(s_e\), since the extra leaves have positive mass. In either case a strictly concave quadratic term increases under averaging. Thus the trial vector on \(T\) has Rayleigh quotient strictly greater than \(\rho(C)\).
