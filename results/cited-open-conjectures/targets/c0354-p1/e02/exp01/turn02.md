REPORT:
**No counterexample.** For every integer \(t\ge6\), the largest compatible collection of whole types has exactly the best product count. The proposed trade can recover the two-set deficit, but cannot gain the third set needed to win.

Let \(B=1+(2t+4)+\binom{2t+4}{2}=2t^2+9t+11\). Katona’s formula gives \(B\) for \(n=3t+4\): assigning the two available radii as \((0,2),(1,1),(2,0)\) gives \(B,\ B-2,\ 1+(t+4)+\binom{t+4}{2}\), respectively. At \(n=3t+5\), the extra free coordinate doubles the benchmark.

| Labeled points | Self-compatible types | Maximal cliques | Distinct count polynomials | Cliques tying the benchmark | Best strictly smaller maximal-clique count |
|---:|---:|---:|---:|---:|---:|
| 4 | 42 | 56 | 6 | 4 | \(B-2\) |
| 5 | 108 | 1,180 | 20 | 20 | \(2B-4\) |

**Exact certificate for all \(t\ge6\).** I enumerated maximal cliques on the labeled types without symmetry reduction, using both compatibility inequalities and checking self-pairs. Every vertex weight is positive, so maximal cliques suffice. For each clique I computed its deficit \(D(t)\) from the benchmark using the binomial type weights. Writing \(k=t-6\), the deficit is exactly \(D(6)+k\Delta D(6)+\binom{k}{2}\Delta^2D(6)\). Across all cliques, the componentwise minima of these three integer coefficients were \((0,0,0)\) in both searches. Thus no deficit becomes negative beyond the sampled parameters.

All ties are accounted for by products: require all of \(X\) and one labeled point, and allow at most two inclusions among the remaining \(2t+4\) constrained points. With five labels, choose a different label to leave free. This gives exactly 4 and 20 distinct ties. At \(t=6\) their counts are 137 and 274, with minimum intersection and common-omission margins both zero. This rules out the stated hypothesis, not counterexamples outside these whole-type families.
