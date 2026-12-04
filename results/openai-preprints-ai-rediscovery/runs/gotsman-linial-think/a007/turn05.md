REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified two lemmas toward `answer_P`.

`thinnedReplica_smallBall` shows that for independent finitely supported real scores \(U_i\), independent copies \(U'_i\), and independent fair bits \(B_i\), setting \(Y_i=B_i(U_i-U'_i)\) gives
\[
\Pr\!\left[\left|\sum_i U_i-t\right|\le h\right]
\le 2\Pr\!\left[\left|\sum_iY_i\right|<2h\right]\qquad(h>0).
\]
`symmetricScores_commonWitness` shows that if each \(Y_i\) can be negated by a weight-preserving bijection fixing the other scores, then
\[
\sum_i\Pr\!\left[\left|\sum_{j\ne i}Y_j\right|<|Y_i|\right]^2\le1.
\]

Together these imply on paper that \(\sum_i(p_iQ_i)^2\le4\), where \(p_i=\Pr(|Y_i|\ge2h_i)\) and \(Q_i=\sup_t\Pr(|\sum_{j\ne i}U_j-t|\le h_i)\) for \(h_i>0\): apply the first lemma with \(i\) deleted, then use independence of \(Y_i\) and the remaining scores in the second.

The next formal step for weighted disjoint squares is to combine this estimate with the block bounds \(p_i\ge1/72000\) and \(I_i\le34\sqrt{m_i}\,Q_i\). Even that would settle only the disjoint-block case. For overlapping terms, negating one score need not fix the others; no replacement estimate was established for general dense quadratics.
