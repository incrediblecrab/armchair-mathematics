REPORT: No explicit \(\kappa>0\) was proved. The strongest verified unconditional `answer` remains \(\kappa=0\).

`selberg_bounded_gcd_diagonal_witness` compiled without `sorry`. For every \(M\ge1\), it constructs real coefficients with \(b_1=1\) and \(|b_d|\le1\) for every \(d\), satisfying
\[
\sum_{1\le h,k\le M}\frac{\gcd(h,k)}{hk}\,b_hb_k
=\frac1{W_M},\qquad
W_M=\sum_{\substack{1\le n\le M\\n\ \mathrm{squarefree}}}\frac1{\varphi(n)}.
\]
Together with the previously verified minimum, this shows that imposing \(|b_d|\le1\) costs nothing on the finite diagonal.

The next step is to use this coefficient bound in the off-diagonal estimate for \(M\le T^{2/9}\), starting by justifying differentiation under the Mellin packet integral. The dual sum, cross term, and remainder of the mollified moment still need quantitative bounds. No contour estimate converting that full moment into a positive proportion of **simple** critical-line zeros was established.
