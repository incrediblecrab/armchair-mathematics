REPORT: Neither `answer_P` nor `answer_notP` was proved. Three `sorry`-free lemmas compiled for \(K_4\)-free graphs. `exposed_edge_blocker_profile` gives an exact binomial count of independent sets in which all \(j\) occupied neighbors of \(u\) are also neighbors of \(x\), for an edge \(ux\). `common_blocker_trace_contraction` bounds the sum of the \(m\)th powers of the corresponding \(z\)-weighted trace counts by the number of independent sets with a listed trace when \(z\ge0\) and \((1+z)^m\le2\).

`exposed_star_layer_bound` gives a tail estimate after exposure. Fix \(A\subseteq N(x)\), choose a uniform independent set \(K\) of \(G[A]\), and let \(F=A\setminus(K\cup N(K))\). Summing the compiled inequality over layers \(k<j\) gives, for \(1\le j\le t\),
\[
\binom tj\,\mathbb E\!\left[\mathbf1_{\{|K|<j\}}
  |\{u\in F:\deg_{G[F]}(u)\ge t\}|\right]
\le \alpha(G[A])\,\Pr(j\le |K|<2j).
\]
The reason is that adding \(j>k\) leaves to an occupied \(k\)-set produces a set in which every possible star center hits more than half the vertices. Any two centers therefore share a neighbor and cannot be adjacent in the triangle-free link.

The remaining gap, already for \(r=4\), is that this **upper** bound does not show how many common neighbors survive exposure together. The next step is to use the exact blocker profile on edges lying in many triangles to obtain a **lower** bound on that survival when the exposed link has many independent sets but small mean independent-set size. An unexposed triangle count alone gives no such bound.
