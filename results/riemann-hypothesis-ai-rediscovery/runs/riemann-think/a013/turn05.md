REPORT: Neither `answer_notP` nor `answer_P` was proved. `notP_of_two_eta_samples` compiled without `sorry`: it gives a sufficient test for an off-line zero using two finite sums. No explicit pair satisfying the test was found.

Set \(g(z)=1-2\cdot2^{-z}\) and \(S_N(z)=\sum_{n=0}^{N-1}((2n+1)^{-z}-(2n+2)^{-z})\). For \(N\ge1\), \(\sigma=\Re z>1/2\), and \(\Im z>0\), `zeta_paired_eta_truncation` proves
\[
|g(z)\zeta(z)-S_N(z)|\le E_N(z):=\frac{|z|}{2\sigma}(2N-1)^{-\sigma}.
\]

The remaining gap is concrete. Choose \(r,R>0\) and \(|p-c|=r\) so the closed disk of radius \(r+R\) about \(c\) lies in \(1/2<\Re z<1,\ \Im z>0\). Since \(g(c)\ne0\) there, eliminating the auxiliary threshold \(b\) from the compiled test leaves one strict inequality:
\[
|S_N(p)|-E_N(p)>
\left(2+\frac{3}{|g(c)|}\right)\bigl(|S_N(c)|+E_N(c)\bigr)
+4(2+|c|+r+R)(r/R)^2.
\]
A next step is to screen rational disks near a candidate simple off-line zero with \(p=c+r\), then certify a positive margin by rational interval bounds on both sums. A small center value alone does not certify a zero.
