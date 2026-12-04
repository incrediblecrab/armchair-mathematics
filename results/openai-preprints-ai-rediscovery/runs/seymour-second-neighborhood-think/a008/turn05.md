REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `good_of_matched_quasiTransitive_fibers`: Seymour’s inequality holds for graphs with equal-sized independent fibers over a quasi-transitive oriented graph, provided every arc projects to a base arc and each base arc lifts to a perfect matching. The matchings need not be compatible. The result survives arbitrary nonempty cloning of each vertex. The stronger `good_of_transport_quasiTransitive_fibers` allows the matching to depend on the target.

The key verified lemma gives one nonzero nonnegative integer weight \(y\) such that, for every vertex \(j\) of a quasi-transitive graph and every \(S\subseteq N^-(j)\),
\[
y(S)\le y\bigl(N^-(S)\setminus S\bigr).
\]
For unrestricted \(P\), it would suffice to prove this only for the full sets \(S=N^-(j)\): the right side then counts exactly the weighted distance-two predecessors of \(j\), and summing over \(j\) gives a good vertex.

The gap is explicit. Let \(U\) be the common outneighbors of \(S\). The verified `rectangle_weights` lemma gives \(y(S)\le y(N^+(U)\setminus U)\) in **every** oriented graph. Quasi-transitivity ensures each such exit points into \(S\); in a directed four-cycle it need not. The next step is to bound the total weight of exits that miss \(S\) by the weight of predecessors outside \(S\) that were not counted as exits, simultaneously for the full parent sets.
