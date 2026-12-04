REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** Under the logged power-norm formula and weak recurrence for \(W\), every \(B\) commuting with \(W\) satisfies \(\|B\|\le 52\|B-K\|\) for every compact \(K\). Taking \(K=B\) rules out every nonzero compact commuter. This closes the compact-commutant question for \(W\) under those hypotheses; it does not decide whether \(W\) has an invariant subspace.

**Ternary ratio.** Put \(d=3^m\) and write \(\|W^d\|=2^{-E_m}\) using the logged floor sum. At \(3d\), the leading term and each old summand triple, since each old divisor \(3^j\) divides \(d\). The one new summand is \(2\cdot 3^m\lfloor 3d/3^{m+1}\rfloor=2d\). Thus \(E_{m+1}=3E_m+2d\). For \(X_m=W^d/c_m\) with \(|c_m|=\|W^d\|\), this gives
\[
\|X_m\|=1,\qquad \|X_m^3\|=\frac{\|W^{3d}\|}{\|W^d\|^3}=2^{-2d}.
\]
Consequently \(S_m=-3X_m^2\) satisfies \(\|S_m\|\le3\) and \(\|S_m^3\|\le27\cdot2^{-4d}\to0\).

**Distance estimate.** Factoring \(I-S_m^3\) gives
\[
\|z\|\le13\|(I-S_m)z\|+\|S_m^3\|\|z\|,
\]
because \(\|I+S_m+S_m^2\|\le1+3+9\). Fix \(x\) and put \(u_m=(I-S_m)x\). Weak recurrence gives \(u_m\rightharpoonup0\), while \(\|u_m\|\le4\|x\|\). Thus \(Ku_m\to0\) in norm: every subsequence has a norm-convergent further subsequence by compactness, and its limit must be the weak limit zero. Since \(S_m\) is a scalar multiple of a power of \(W\), it commutes with \(B\). Applying the estimate to \(z=Bx\) and using
\[
\|(I-S_m)Bx\|=\|Bu_m\|\le4\|B-K\|\|x\|+\|Ku_m\|
\]
gives the claimed bound upon taking limits and then the operator norm.

The same argument gives **\(16\) in place of \(52\)** for this normalization, without further hypotheses: \(\|S_m^2\|=9\|X_m^4\|\le9\cdot2^{-2d}\to0\). Factoring \(I-S_m^2=(I+S_m)(I-S_m)\) therefore replaces \(13\) by \(4\) in the limit estimate. This strengthening is an algebraic deduction, not a Lean-checked claim.

**Lean status.** Turn 5 contains the exact proof text for `ternary_power_norm_ratio`, `compact_commuter_distance`, and `ternary_compact_commutant`, with their helpers. Lean reported no errors in those declarations. The whole-file run did **not** compile cleanly: the supplied `strip_polynomial_factors` proof used induction branch `h` where the runner expected `ind`. The concrete weak recurrence and power-norm formula for \(W\) remain hypotheses of `ternary_compact_commutant`, not conclusions of that formalization.
