REPORT: Neither `answer_P` nor `answer_notP` was proved. Two `sorry`-free Lean lemmas compiled. `book_thinning_distinct_blockers` shows that, for a maximum independent set \(I\) in a \(K_4\)-free graph, the common neighbors of an edge outside \(I\) can be matched to distinct blockers in \(I\) outside that edge’s common neighborhood. The same witnesses work for every deletion \(T\subseteq I\): each page freed by \(T\) loses its assigned witness.

`reserved_batch_blocker_matching` gives a two-batch consequence. For disjoint independent sets \(R,A\) outside \(I\), write \(B_X=I\cap N(X)\), \(\delta_X=|B_X|-|X|\), and let \(\nu(R,A)\) be the maximum matching size between the batches. Then
\[
|B_R\cap B_A|\le \delta_R+\delta_A+\nu(R,A).
\]
This inequality is a deduction, not a separately compiled theorem: the lemma assigns distinct slots to \(A\), of which at most \(\delta_R\) are exceptions, at most \(|B_A\setminus B_R|\) are fresh blockers, and the assignments into \(R\) form a matching.

The missing step, already for \(r=4\), is to turn this local constraint into a logarithmic lower bound. A concrete next target is to show that hypothetical failure forces two disjoint page batches whose shared blockers outnumber their combined surplus and cross-matching capacity. High triangle incidence alone gives no such estimate.
