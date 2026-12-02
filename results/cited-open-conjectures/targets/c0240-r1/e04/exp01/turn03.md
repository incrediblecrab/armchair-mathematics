REPORT:

**No counterexample exists when \(|D|=5\).** Using the two-witness obstruction from the research log, the all-orders computation gives an exact maximum of **32**. It is attained by taking all \(S\supseteq B\): every intersection contains \(B\) itself, and the five points outside \(B\) can be chosen freely. The density is \(32/2^n=2^{-|B|}\).

For the upper bound, a downward-closed omission family with no pair has at most \(1+|D-D|\le22\) members. A larger family therefore contains a pair, normalized to \(\{0,h\}\). In a strict winner every omission must lie in at least three distinct hosts, by the two-witness obstruction. In particular \(|D\cap(D+h)|\ge3\), leaving at most two runs outside full \(h\)-cycles.

The five run and full-cycle templates yielded **754 labeled triple-sum signatures**, counted separately by template. This covers all cyclic orders, not just orders below a cutoff: the computation sampled every intersection of equality lines in \((\mathbb Q/\mathbb Z)^2\), each line away from its intersections, and the region off all lines. Triple-sum equalities determine compatibility because pool coordinates are differences of elements of \(D\): testing \((d_i-d_j)-(d_k-d_l)=d_r-d_s\) is itself a triple-sum comparison.

Of the 754 signatures, 3 had fewer than three distinct anchor hosts, 727 had at most 32 eligible omissions, and 24 required a clique test. **None had a 33-clique.** Those last 24 also admit short independent certificates:

- **18 signatures** reduce to \(n=6,\ D=\{0,1,2,3,4\}\). The 42 eligible omissions include ten complementary pairs of triples. Each pair has union equal to the whole group, so at most \(42-10=32\) omissions can coexist.
- **6 signatures** reduce to \(n=7\) with the same \(D\), and pools of size 34. In integer subset masks (bit \(i\) denotes point \(i\)), two vertex-disjoint incompatible pairs are \((5,112),(6,80)\) for \(h=1\), and \((3,56),(5,112)\) for \(h=3\). Each union leaves no two cyclically consecutive points uncovered, so it fits in no host. Thus at most \(34-2=32\) omissions can coexist.

This settles the five-point-complement hypothesis in favor of the conjectured density; it does not settle the conjecture for arbitrary \(B\).
