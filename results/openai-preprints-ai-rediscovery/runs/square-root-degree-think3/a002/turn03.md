REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean verified `SupportMixDual.supportMix_iff_mask_test` without `sorry`: for any real \(f\), a `FourierSupportMix f` exists **if and only if** for every real weight vector \(r\), some \(S\) with \(\widehat f(S)\ne0\) satisfies
\[
\left(\sum_i\widehat f(\{i\})r_i\right)^2\le \sum_{i\in S}r_i^2.
\]
Thus although \(S\) may depend on \(r\), passing every test guarantees a **single** support mixture that certifies them all.

The remaining gap is Booleanity: no argument shows that every Boolean table admits such a mixture, and no table without one was found. The proof gives a concrete next search: for candidate tables with at least eight contributing coordinates, project the singleton vector \(a\) onto the compact convex region of achievable vectors. If the nearest point \(y\) differs from \(a\), then \(r=a-y\) strictly violates every supported-mask bound. That strict gap permits rounding \(r\) to rational weights and checking the witness against the table’s exact Walsh coefficients.
