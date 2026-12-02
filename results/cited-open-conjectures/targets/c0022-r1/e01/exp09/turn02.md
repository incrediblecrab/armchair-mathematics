REPORT:
**Ordinary Odd graphs provide no counterexample.** For every \(KG(2d+1,d)\), the objective \(R_i=i^2/S_i\) in (2) is strictly increasing, so its unique maximum is at \(i=d\). This rules out the entire family, not just the diameters tested.

For \(d\ge2\), the graph on \(d\)-subsets with disjointness as adjacency has \(k=d+1\) and \(\theta_1=d-1\). Its intersection counts are \(c_i=\lceil i/2\rceil\), \(b_i=k-c_i\) for \(i<d\), and \(b_d=0\). Writing \(\Delta_i=S_i-S_{i-1}\), the paper’s cosine recurrence (7) gives \(b_i\Delta_{i+1}-c_i\Delta_i=k-2S_i\), with \(S_0=0\) and \(\Delta_1=1\). Exact symbolic substitution, including both parities of the terminal row, verifies
\[
\Delta_{2s+1}=1-\frac{2s}{d},\qquad
\Delta_{2s+2}=1-\frac{2s}{d-1}
\]
for indices through \(d\).

The successive drops in these increments alternate between \(\frac{2s}{d(d-1)}\) and \(\frac{2(d-s-1)}{d(d-1)}\), both nonnegative. The last increment is positive: \(1/(d-1)\) for even \(d\), \(1/d\) for odd \(d\). Thus the average \(S_i/i\) is positive and nonincreasing, giving the strict certificate \(R_{i+1}/R_i\ge(i+1)/i>1\).

Direct graph enumeration verified the layer counts and second eigenvalue for \(d=1,\ldots,7\); exact rational recurrence checks verified strict increase for \(d=2,\ldots,128\). At \(d=1\) the graph is a triangle and \(R_1=1\). The calculation does not address bipartite doubles or settle the general conjecture.
