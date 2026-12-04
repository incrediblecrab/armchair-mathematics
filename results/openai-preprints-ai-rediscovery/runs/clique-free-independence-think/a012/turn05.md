REPORT: Neither `answer_P` nor `answer_notP` was proved. `heavy_overlap_partition_moment` and `weighted_blocker_deletion` compiled without `sorry`. The latter shows that for a uniform independent set \(I\) of \(G[W]\) and \(H\subseteq W\),
\[
\left(\mathbb E\prod_{y\in I\cap H}w_y\right)^2\le \Pr(I\cap H=\varnothing)
\]
whenever \(w\ge0\) and \(4\sum_{y\in A}w_y\le\alpha(G[A])\) for every \(A\subseteq H\). The \(K_4\)-specific `occupied_page_spine_overlap_tail` did not compile: its six reported errors use `G.symm` as a function instead of taking `.symm` of the corresponding adjacency hypothesis.

**Informal consequence:** One can apply the compiled bound without conditioning on an occupied page. In a nonempty \(D\)-regular graph, let \(I\) be a uniform independent set, \(p_y=\Pr(y\in I)\), and \(\bar p=\mathbb E|I|/n\). For each \(u\), choose a random independent subset \(J_u\) of \(N(u)\) with inclusion probabilities \(m_{uy}>0\). The weights \(w_y=m_{uy}/4\) satisfy the hypothesis because \(\mathbb E|J_u\cap A|\le\alpha(G[A])\). Toggling \(u\) gives \(\Pr(I\cap N(u)=\varnothing)=2p_u\). Jensen’s inequality, first over \(I\) and then over \(u\), gives
\[
\frac1n\sum_u\sum_{y\sim u}p_y\log(4/m_{uy})
\;\ge\;\tfrac12\log(1/(2\bar p)).
\]

An \(O_r(D\bar p)\) upper bound on the left would force \(D\bar p=\Omega_r(\log D)\). **The gap is controlling the small inclusion probabilities.** Already for \(r=4\), common-neighbor sets \(N(u)\cap N(b)\) with \(b\sim u\) supply independent choices for \(J_u\), but many triangles in \(N[u]\) do not guarantee good coverage of the neighbors carrying the \(p_y\)-mass. The next target is to cover those poorly covered neighbors by other independent subsets of \(N(u)\), or extract the required large independent set from them directly.
