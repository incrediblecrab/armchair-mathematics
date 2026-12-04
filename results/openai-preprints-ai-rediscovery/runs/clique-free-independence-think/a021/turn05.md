REPORT: Neither `answer_notP` nor `answer_P` was proved. `overlay_avoiding_restriction` compiled without `sorry`: for families \(A_i,B_i\) of \(k_i\)-sets on \(N\) vertices, with \(k_i>0\), one permutation and at most \(\sum_i |A_i||B_i|/\binom N{k_i}\) vertex deletions eliminate every match. The clique-locality lemma also typechecked. The full graph certificate did not compile: `overlay_pull_degree` still needs to unfold adjacency in `G.comap e` after simplifying neighbor membership.

**Consequence, not formalized end to end:** For two \(K_r\)-free layers of maximum degree \(D\), match an edge of each layer against a pair with a common neighbor in the other. These two tests together cost \(O(D^3)\) deletions, independent of \(N\): each layer has at most \(ND/2\) edges and \(N\binom D2\) such pairs. Eliminating the matches makes every clique belong to one layer.

**Remaining construction gap:** Seek fixed-\(r\), \(K_r\)-free seeds \(T\) on \(b\) vertices, of maximum degree \(D\to\infty\), with an integer \(1\le a\le b\) and \(t>0\) satisfying
\[
Z_T(t)^2<t^{2a}\binom ba,\qquad \frac{aD}{b\log D}\longrightarrow0,
\]
where \(Z_T(t)=\sum_{I\text{ independent}}t^{|I|}\). For two layers each consisting of \(m\) disjoint copies of \(T\), the additional deletion cost to forbid independent \(am\)-sets is at most \(\bigl(Z_T(t)^2/(t^{2a}\binom ba)\bigr)^m\), since \(\binom{bm}{am}\ge\binom ba^m\). Thus replication absorbs the clique deletions without increasing the degree. The wheel certificate supplies the strict first inequality at bounded degree; no seed sequence satisfying both conditions was found.
