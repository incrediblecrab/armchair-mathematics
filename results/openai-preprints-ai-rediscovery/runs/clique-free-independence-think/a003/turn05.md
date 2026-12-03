REPORT: Neither `answer_P` nor `answer_notP` was proved. Two `sorry`-free lemmas compiled. `thin_away_exceptional_triangles` extracts a set of maximum degree at most \(d_0\) avoiding every designated triple. For a uniform \(s\)-vertex sample with \(s\ge3\), the loss from \(s\) is at most the expected number of sampled edges divided by \(d_0+1\), plus the expected number of sampled designated triples.

`blocker_link_degree_tail` proves that in a \(K_4\)-free graph, for \(A,B\subseteq N(x)\), \(t>0\), \(|B|\le Kt\), and \(L=\{u\in A:|N(u)\cap B|<t\}\), every threshold \(j\) satisfies
\[
|A|\le (K+j+1)\alpha(G[A])+|\{u\in L:\deg_{G[L]}(u)>j\}|.
\]
Thus killing all triangles \(xuv\) with \(u,v\in L\) gives \(\alpha(G[A])\ge |A|/(K+1)\) for every surviving sublink \(A\), even if the blockers do not survive. The separate `hard_link_trace_descent` submission did not compile: its doc comment preceded `set_option` rather than the theorem.

**Remaining gap, already for \(r=4\):** choose blockers with fixed \(K\) in a putative \(D\)-regular counterexample so that only \(O(nD^{2-\varepsilon})\) triangles are exceptional for some fixed \(0<\varepsilon<1\), or turn their abundance into a large independent set. That polynomial saving would permit sampling at density \(\Theta(D^{-1+\varepsilon/2})\), retaining a constant fraction of the sample with degree cap \(O(D^{\varepsilon/2})\) and the hereditary link bound above. Neither the saving nor the alternative was established.
