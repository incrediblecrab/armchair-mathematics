REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean accepted `weighted_certificate_load` without `sorry`. For sensitive blocks \(B_j\) at \(x\) with positive weights \(w_j\), let \(W=\sum_j w_j\) and \(\ell_i=\sum_{j:i\in B_j}w_j\). Choose any certificate \(C_j\supseteq B_j\) at each flipped endpoint. There is a single \(z\) with \(f(z)=f(x)\) such that
\[
W^2\le 2d(z)\sum_j w_j\sum_{i\in C_j}\ell_i,
\]
where \(d(z)\) counts sensitive coordinates at \(z\) that still agree with \(x\). Lean also accepted `minimal_certificate_face_charge`: on a minimal certificate face, one point accounts for the certificate’s size using the outside-face sensitive directions of its sensitive neighbors.

The gap is that the weighted certificate cost is not controlled by sensitivity. In particular, a unit-congestion violation \(W>s(f)^2\) would force **every** endpoint-certificate choice to have weighted mean cost \(\frac1W\sum_j w_j\sum_{i\in C_j}\ell_i>s(f)/2\). The next step is to weight the face-charge argument by \(\ell_i\) and test whether such costly certificates can coexist with the local sensitivity budgets specifically when \(W>s(f)^2\); an unconditional certificate-cost bound is not needed.
