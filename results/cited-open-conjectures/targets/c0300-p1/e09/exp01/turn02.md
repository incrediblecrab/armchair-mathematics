REPORT:

No counterexample. **All 90 fullerenes of orders 26 through 40 have an independent set meeting every pentagon in exactly two vertices.** Dual face-spiral generation produced \(1,2,3,6,6,15,17,40\) pairwise nonisomorphic graphs at the successive even orders, matching the fullerene census. For each graph, an exact SAT search found such a set, and its independence and all twelve intersection sizes were checked directly.

For pentagon-incidence weights, two vertices per pentagon attain the upper bound, so **\(W=60,\ A=24,\ D=3W-8A=-12\)** in every case. The same set is optimal for *every* nonnegative face weighting: if \(\sum_F\lambda_F=1\), it has weight \(\sum_F 2\lambda_F=2\), and no independent set can have more. Thus the optimized loss is exactly **zero** on every graph, not greater than \(1/8\).

One reproducible certificate is the order-26 graph with graph6 encoding ``YhcGKC@OG?c@?@C?_?GG@??CA?G??G@?C?G@??_??@?_?@@???`???K_`` and zero-based independent set \(\{0,2,6,9,13,15,18,20,21,23\}\). The pentagon-weight hypothesis is ruled out throughout the requested range; this does not settle the fractional coloring conjecture for arbitrary vertex weights.
