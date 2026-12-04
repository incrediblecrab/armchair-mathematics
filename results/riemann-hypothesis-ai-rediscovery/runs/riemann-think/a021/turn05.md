REPORT: Neither `answer_notP` nor `answer_P` was proved. No off-line zero was exhibited. `eta_pair_truncation_right` and `notP_of_finite_eta_affine_certificate` compiled without `sorry`. For \(H(s)=1-2^{1-s}\) and \(S_N(s)=\sum_{m=1}^{2N}(-1)^{m-1}m^{-s}\), the verified truncation bound is \(|H(s)\zeta(s)-S_N(s)|\le 2|s|/\sqrt N\) when \(\Re s>1/2\), \(\Im s>0\), and \(N\ge1\).

The remaining gap on this route is one explicit \(N,c,r\) with \(0<r<\min(\Re c-1/2,\,1-\Re c,\,\Im c)\) satisfying a finite inequality. Write \(A=S_N(c)\), \(B=S_N'(c)\), \(\delta=2/\sqrt N\), and \(E=\sum_{m=1}^{2N}m^{r-\Re c}(r\log m)^2\). Eliminating the auxiliary threshold \(b\) from the compiled certificate gives the test
\[
3(|A|+\delta|c|)<|H(c)|\bigl(r|B|-|A|-E-\delta(|c|+r)\bigr).
\]
It would force a ζ zero inside the disk. The next step is to screen candidate centers near zeros of \(S_N\) and certify this **strict inequality** by interval bounds in Lean; a zero of the finite sum alone does not suffice.
