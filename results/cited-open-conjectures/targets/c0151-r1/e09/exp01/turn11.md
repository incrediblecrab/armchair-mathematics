REPORT:
No counterexample was found. Across 180 starts on cores of 10–20 cells, all 157 blow-ups audited in the first search and all 2,789 audited in the second satisfied (3) by exact arithmetic. The largest \(s^+/n^2\) attained was \(9/16\), at balanced complete four-partite graphs. The search did not merely return that equality case: 1,817 samples lay in the necessary density window, had connected complements, and admitted neither a \(1+3\) nor a \(2+2\) clique-budget partition.

The highest-scoring of those 1,817 samples has NetworkX graph6 encoding `br"SnMz[\z|urZszXmvzs]|ELz~ldxn^lu|{"`. Replace cell \(i\) by an independent set of size \(t_i^2\), adding all edges between adjacent cells, with
\[
t=(272,197,759,720,1064,998,1200,768,811,177,215,665,783,794,712,1079,1078,820,941,1029).
\]
Clique enumeration gave \(\omega=4\), and \(n=13{,}236{,}214\). Exact root isolation for \(B\operatorname{diag}(t_i^2)\), whose nonzero eigenvalues are precisely those of the blow-up, found six positive eigenvalues counted with multiplicity and certified
\[
\frac{551709702881}{10^{12}}\le \frac{s^+}{n^2}
\le \frac{551709702882}{10^{12}}<\frac9{16}.
\]

Moreover, **any three** of these 20 cell masses can vary independently over all nonnegative values, with the other 17 kept in their stated ratios, without crossing \(9/16\). Rational Gram bounds and exact quadratic sign checks certified \(s^+/n^2\le 56249/100000\) on all \(\binom{20}{3}=1140\) such families.

The weighted-core hypothesis looks **unpromising, not disproved**. The three-cell result excludes continuous families, but it does not cover simultaneous changes to all 20 masses or all \(K_5\)-free cores.
