REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`. Write \(Z(U)\) for the number of independent sets in \(U\), \(I_U\) for a uniformly chosen one, and \(p_v=\Pr(v\in I_V)\).

`low_overlap_partition_bound` proves that in a \(K_4\)-free graph, if \(A,B\subseteq N(x)\), \(B\ne\varnothing\), \(t>0\), \(|B|\le Kt\), and \(L=\{v\in A:|N(v)\cap B|<t\}\), then
\[
\bigl(\mathbb E z^{|I_A\setminus L|}\bigr)^2\le Z(L)/Z(A)
\qquad\text{for }z\ge0,\ (1+z)^{2K}\le2.
\]
`exceptional_neighbors_occupancy_moment` transfers the resulting bound to the whole graph. Taking \(A=N(x)\) and \(H_x=N(x)\setminus L_x\) gives
\[
\bigl(\mathbb E z^{|I_V\cap H_x|}\bigr)^2\le 2p_x+\sum_{v\in L_x}p_v.
\]

For a \(D\)-regular graph, let \(\bar p=n^{-1}\sum_v p_v\). Averaging and applying Jensen gives the following consequence, not separately formalized:
\[
\frac1n\sum_x\sum_{v\in L_x}p_v\ \ge\ z^{2D\bar p}-2\bar p.
\]
Thus any \(K_4\)-free counterexample sequence with \(D\bar p=o(\log D)\) must have average exceptional occupancy at least \(D^{-o(1)}\) for every such choice of blocker sets with fixed \(K\) and fixed admissible \(0<z<1\). The gap is that this controls occupancy on low-overlap edges, not joint survival on the remaining edges. The next step is to choose \(B_x\) from a maximum independent set and show that this forced low-overlap mass permits a profitable exchange. No such implication was established, even for \(r=4\).
