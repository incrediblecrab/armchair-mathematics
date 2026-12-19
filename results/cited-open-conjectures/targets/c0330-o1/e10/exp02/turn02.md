REPORT: The helper-reuse hypothesis is ruled out. All nine symbolic checks had residual exactly zero, with no upper bound on \(s\) or \(d\). Both root bounds hold. At the endpoint the audit gives the stronger condition \(R=2t+1\Rightarrow 2c+2tf\le t-1\), so the maximum column must be masked by **zero** rows. No counterexample to the conjecture was found; this rules out one mechanism, not the conjecture’s remaining cases.

**Incidence certificate.** Fix a column \(i\) of degree \(R>t\), put \(a=R-t+1\), and let \(M,U\) be the rows masking and not masking \(i\), respectively, with \(f=|M|\). A repaired edge needs an \(s\)-clique of common neighbors. At most \(s+t-1-R=s-a\) can be columns. For a \(J\)-edge at \(i\), the root cannot help: it is adjacent to no row, and even with the eligible columns it falls short of \(s\). Thus \(U\) contains an \(a\)-clique. For a repair between \(i\) and a masked row, the root is not a common neighbor, so each masked row needs at least \(a\) neighbors in \(U\). Writing \(\ell_u\) for host row degree, the exact unused incidence count is
\[
\sum_{u\in U}\ell_u-a(a-1)-af
=2\left(e(U)-\binom a2\right)+\sum_{v\in M}\bigl(|N_H(v)\cap U|-a\bigr)\ge0.
\]
Even if every masked row uses the same helpers, its edges to those helpers are distinct.

**Remaining charge.** Write \(b_u\) for mask size, \(v_u=t-b_u\) for vacant cover slots, and \(Q=\sum_u(\ell_u+2(t-1)-2b_u)\). Call a column heavy if \(r_j=\deg_J(j)>t\), and write \(f_j\) for its mask frequency. Every heavy column belongs to every row’s extending \(t\)-cover. Set \(z_u=v_u-\mathbf1_{u\in U}\), reserving a slot for \(i\) exactly when needed; let \(p_u\) count the *other* unmasked heavy columns and \(g=\sum_{j\ne i,\ \mathrm{heavy}}r_j\). After subtracting \(a(a-1)+(R-1)f+g\) from \(Q\), the exact remainder is the unused incidence count above plus
\[
\sum_{u\in M}(\ell_u-b_u)+\sum_{u\in U}z_u
+\sum_u(z_u-p_u)
+\sum_{j\ne i,\ \mathrm{heavy}}(d-f_j-r_j).
\]
Every term is nonnegative: \(\ell_u-b_u=d-\deg_F(u)\), distinct unmasked heavy columns need distinct slots in that row, and \(f_j+r_j=\deg_F(j)\le d\).

**Root bounds.** Put \(X=\max(R,2t)\). The edge budget gives \(Q\le 2e(J)-t(t-1)-2c\), with exact slack \(2(D-D_0)\). Also \(Q=(t-2)d+\sum_u(\ell_u-b_u+v_u)\), and the vacancies cover at least \(\sum_{\rm heavy}r_j\) slots in total. On any fixed \(t\)-cover, after subtracting the heavy degrees from \(2e(J)\), each heavy column contributes at most \(R\) and each light one at most \(2t\). Hence
\[
(t-2)d\le tX-t(t-1)-2c.
\]
Keeping \(i\) separate and applying the incidence certificate instead gives
\[
2c+(R-1)f\le 2R+(t-1)X-t(t-1)-a(a-1).
\]
At \(R=2t+1\) the right side is exactly \(t-1\). At \(R=2t+2+x\), \(x\ge0\), it is exactly \(-4-(t+4)x-x^2\), impossible for \(c\ge1\). Thus \(R\le2t+1\) for every parameter, not just the screened rows.
