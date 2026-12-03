REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`. `cliqueFree_independent_set_entropy` shows that for the independent sets of any induced subgraph of a \(K_{r+1}\)-free graph, their count \(Z\) and mean size \(\mu\) satisfy
\[
\log Z-1\le \mu r\log(1+\log Z/\log 2).
\]
`occupancy_of_neighborhood_entropy` turns this estimate on available neighborhoods into \(\mathbb E[\sum_{x\in I}(D+\deg x)]\ge kn\) for a uniform independent set \(I\), provided \(r,k>0\) and \(D\ge k[1+\exp(2+2kr\log(1+2kr/\log 2))]\).

For maximum degree at most \(D\), the two lemmas therefore imply \(\alpha\ge kn/(2D)\). This corollary was not separately compiled. For fixed \(r\) and large \(D\), the threshold permits \(k\) of order \(\log D/\log\log D\); the requested bound needs order \(\log D\).

The most promising next step is to average over conditioned neighborhoods rather than strengthen the entropy estimate for every neighborhood. Concretely, it would suffice to show that, for a uniform vertex \(v\) and uniform independent set \(I\), conditioning on \(I\) outside \(N[v]\) leaves an available neighborhood with either \(Z\le D/\log D\) or \(\mu\ge c_r\log D\) with probability bounded below in terms of \(r\) alone. On either event the conditional score \((D+Z\mu)/(1+Z)\) is already of order at least \(\log D\). No such probability bound was established.
