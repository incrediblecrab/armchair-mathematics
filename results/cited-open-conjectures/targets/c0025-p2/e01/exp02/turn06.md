REPORT:

**None of the three Fischer coset actions is a counterexample.** The \(\mathrm{Fi}_{22}\) action gives an exact derangement count. For the other two, exact lower bounds suffice to prove \(325D>89|G|\), without determining \(D\).

| \(G\) | \(H\) | \(|G|\) | Result for \(D/|G|\) |
|---|---|---:|---|
| \(\mathrm{Fi}_{22}\) | \(2.\mathrm{PSU}_6(2)\) | 64561751654400 | \(=3550199/7960680\) |
| \(\mathrm{Fi}_{23}\) | \(2.\mathrm{Fi}_{22}\) | 4089470473293004800 | \(\ge 404439160925050268749/1239426624920110652025\) |
| \(\mathrm{Fi}_{24}'\) | \(\mathrm{Fi}_{23}\) | 1255205709190661721292800 | \(\ge 178632768061494289/680276294614425600+3550199/286584480\) |

For **\(\mathrm{Fi}_{22}\)**, the stabilizer computation covered 114 determinant-one unitary conjugacy types. Three of the four possible lifts of the action on the 1408 pairs gave a noninteger count \(583783200/19\) for a cycle shape of order four, ruling them out. The remaining lift gave **\(D=28792397905920\)** and \(325D-89|G|=3611533422182400\).

For **\(\mathrm{Fi}_{23}\)**, let \(a\) have the computed distribution of the number of fixed points of a uniform \(\mathrm{Fi}_{22}\) element on 3510 points. An element of the \(\mathrm{Fi}_{23}\) point stabilizer fixes at least \(1+a\) points. Fixed-point double counting therefore gives \(\delta(\mathrm{Fi}_{23})\ge E[a/(1+a)]\), the second table entry.

For **\(\mathrm{Fi}_{24}'\)**, the last computation’s initial bound \(L=178632768061494289/680276294614425600\) was *below* the threshold. Counting **both endpoints of a commuting pair** strengthens it enough. In the action on outer Fischer transpositions, fix an ordered commuting pair \(t,r\) and sample its stabilizer \(2.\mathrm{Fi}_{22}\). There are \(a\) fixed common neighbors. The fixed commuting degrees of the endpoints are \(d_t=1+a+2x\) and \(d_r=1+a+2y\), where \(E[x]=E[y]=1/2\): the noncommon neighbors at either endpoint form one stabilizer orbit and are paired by the opposite transposition.

Write \(F\) for the total number of fixed vertices. Since \(\delta=E_G[(F-1)_+]\), summing over fixed ordered commuting pairs gives
\[
\delta\ \ge\ E_{2.\mathrm{Fi}_{22}}\!\left[(1-1/F)(1/d_t+1/d_r)/2\right].
\]
Indeed, for each group element the sum counts each nonisolated fixed vertex with weight \(1-1/F\). The union of the two closed fixed neighborhoods gives \(F\ge 2+a+2x+2y\).

Define \(m(a)=\min_{k\ge0,\ k\in\mathbb Z}\{1/(2+a+2k)+2k/15\}\). The integrand plus \((x+y)/15\) is at least \(m(a)\), yielding the computed \(L=E[m(a)]-1/15\). But when \(a=0\), putting \(s=x+y\) and averaging the two reciprocals gives the stronger lower bound
\[
\frac{1+2s}{2(1+s)^2}+\frac{s}{15}\ \ge\ \frac{37}{90}
\]
with its integer minimum at \(s=2\). This improves \(m(0)=23/60\) by \(1/36\). Since \(\Pr(a=0)=3550199/7960680\), the improved bound exceeds \(89/325\) by at least
\[
\frac{3550199}{286584480}
-\frac{7658278771379183}{680276294614425600}>0.
\]

The full omitted-class labels and the exact \(D\) for the last two actions were not recovered; the stored GAP fusions were unavailable. The comparisons rule out these three actions, not counterexamples elsewhere.
