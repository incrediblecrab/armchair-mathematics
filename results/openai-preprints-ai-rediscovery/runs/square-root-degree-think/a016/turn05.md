REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `AffineChartThinning.one_color_square`: for an exact fractional cover of the positive color with cell masses \(p_b\), write \(\mu=\sum_b p_b>0\) and \(Z=\sum_i X_i\). If each normalized cell law satisfies
\[
\mathbb E_b e^{tZ}\ge e^{t\mathbb E_b Z}(\cosh t)^{r_b}
\quad\text{for every real }t,
\]
with \(0\le r_b\le n\), then
\[
(\mathrm{singletonSum}\,f)^2
\le 16(-\mu\log\mu)\sum_b p_b(n-r_b).
\]
No cover of the negative color is required.

Lean also verified `chart_mgf_minorant`: an affine cell with \(k\) independent coordinates and \(\ell\) nonconstant dependent coordinates admits \(r_b\ge k-\ell\). Thus its deficit \(n-r_b\) is at most twice its codimension.

**Remaining gap:** construct a one-color cover with total deficit \(\sum_b p_b(n-r_b)\le K\,\mathrm{fourierDegree}(f)\) for an absolute \(K\). Since \(-\mu\log\mu\le1/e\), this would prove \(P\) with \(C=4\sqrt{K/e}\). The next step is to minimize this mass-weighted deficit over exact affine covers, charging a cell only once when deleting one independent coordinate eliminates several dependent parities.
