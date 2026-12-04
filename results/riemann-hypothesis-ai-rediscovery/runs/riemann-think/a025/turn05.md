REPORT: Neither `answer_notP` nor `answer_P` was proved. Two conditional lemmas compiled without `sorry`; no explicit disk satisfying either criterion was found.

`notP_of_finite_xi_boundary_fit` proves that a disk \(c+d\{|w|\le1\}\) contained in \(1/2<\Re s<1\) contains a ζ zero under the following test. Set \(F(w)=\texttt{cayleyFilledXi}(c+dw)\) and \(Q(w)=Aw^{m+1}\). Let \(u_i\) form an \(h\)-net of the unit circle, with certified samples \(|F(u_i)-v_i|\le\varepsilon\) and a bound \(|F-Q|\le M\) on \(|w|\le2\). It suffices that
\[
\max_i |v_i-Q(u_i)|+\varepsilon+Mh\le |A|.
\]
The non-strict inequality suffices because the conclusion permits a zero on the disk boundary, which is still inside the open strip.

`notP_of_reciprocal_contour_samples` gives a second test on the same disk. If \(|\zeta(c+dw)|\ge b>0\) on \(|w|=1\), and \(N\) nodes with \(|u_i|\le r<1\) satisfy \(\sum_i u_i^j=0\) for \(1\le j<K\), then `¬ P` follows from
\[
\left|\sum_i\frac{u_i^{m+1}}{\zeta(c+du_i)}\right|>\frac{N r^K}{b(1-r)}.
\]

The missing step is one certified instance. For a candidate simple zero, the most direct next test is the first criterion with \(m=0\) and equally spaced nodes: fit \(A\) from the samples, then check whether the margin \(|A|-\max_i|v_i-Au_i|\) covers both the sample error and the \(Mh\) boundary error.
