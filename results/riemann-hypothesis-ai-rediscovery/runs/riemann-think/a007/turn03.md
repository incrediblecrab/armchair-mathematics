REPORT: Neither `answer_P` nor `answer_notP` is proved. `notP_forces_exponential_reciprocal_jet_cost` compiled without `sorry`. Writing \(X=\texttt{liXiPull}\), it shows that `¬ P` gives a zero \(w\) of \(X\) with \(0<|w|<1\). For each \(|w|<R<1\), there is a constant \(M\ge0\), independent of \(n\), such that every polynomial \(T(z)=\sum_{j<n}b_jz^j\) matching \(1/X\) through degree \(n-1\) satisfies
\[
1+M\sum_{j<n}|b_j|R^j\ \ge\ (1-|w|/R)(R/|w|)^n.
\]

The missing step is an upper bound for the actual reciprocal coefficients. It would suffice to find radii \(R_k\uparrow1\) such that, for each fixed \(k\), the weighted sum grows subexponentially along an unbounded sequence of orders \(n\). Any \(k\) with \(R_k>|w|\) would then contradict the proved bound. The next target is to derive that estimate from the coefficient recurrence for \(X\cdot(1/X)=1\) at zero, without assuming the reciprocal extends to the unit disk.
