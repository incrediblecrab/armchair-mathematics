REPORT: Neither `answer_notP` nor `answer_P` was proved. `zeta_eta_pair_finite_error` and `notP_of_eta_pair_mesh` compiled without `sorry`. For \(B(s)=1-2^{1-s}\) and \(S_N(s)=\sum_{k=0}^{N-1}((2k+1)^{-s}-(2k+2)^{-s})\), the first lemma proves \(\lvert B(s)\zeta(s)-S_N(s)\rvert\le 2|s|/\sqrt N\) whenever \(\Re s>1/2\), \(\Im s>0\), and \(N\ge1\).

The second lemma turns this bound into a counterexample certificate. What is missing is one explicit rectangle \(U\) whose closure lies in \(1/2<\Re s<1,\ \Im s>0\), an interior point \(c\), and a finite boundary \(\delta\)-net \(T\) satisfying, for some \(N\ge1\) and \(b>0\),
\[
|S_N(c)|+2|c|/\sqrt N<|B(c)|b,\qquad
\min_{t\in T}|S_N(t)|>3b+2R/\sqrt N+L_N\delta,
\]
where \(R\) bounds \(|s|\) on the rectangle and \(L_N\) is `etaPairCutoffLip N`. No such witness was found. The next step is to screen candidate rectangles for a strict margin in both inequalities, then certify that margin by interval arithmetic; a small center value alone does not certify a zero.
