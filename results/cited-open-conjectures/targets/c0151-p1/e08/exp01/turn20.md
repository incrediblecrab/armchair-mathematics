REPORT:

No counterexample to (3) was found. **Deletion certificates together with the proposed moment bound certify all 21 ten-cell cores whenever the cell weights take at most four distinct positive values, with no restriction on their ratios.** The hypothesis remains promising, but the 14 cores are not settled at unrestricted weights.

The four-weight result covers all \(21\,S(10,4)=716{,}205\) partitions of the labeled cells into four nonempty groups. For each partition, the calculation covered the entire simplex of group weights by subdivision, accepting a region only when an exact deletion or moment-gap polynomial had nonnegative Bernstein coefficients. The moment leaves needed only \(v=0\). With all ten weights independent, an initial scan of the \(76{,}204{,}800\) weight-order cones certified \(61{,}474{,}737\) by deletion and another \(149{,}988\) by moments. The remaining cones were not counterexamples; further subdivision closed some, but not all.

**Exact stress test.** Among 18,467 integer-weight trials with at least four distinct weights and \(\max w>4\min w\), 1,582 failed both deletion tests. Every one satisfied \(\min U<4/9\). Allowing \(v>0\) strictly improved the optimum in 1,565 cases, although \(v=0\) already sufficed in all 1,582. A separate search maximizing \(\min U\) subject to deletion failure produced 243 endpoints; all had rational upper certificates at most \(428196726/10^9<4/9\).

For a reproducible deletion failure, decode graph6 `I@UmfZr~_` from vertex 0 and replace its vertices by independent cells of sizes
\[
(184,8,8,184,184,184,184,13,13,552).
\]
Here \(n=1514\) and \(\omega=3\): vertices \(3,4,9\) form a triangle and the core is \(K_4\)-free. The best whole-cell deletion values are \(D=-382370\) and \(J=-276102605135\). The unnormalized quotient \(M=A_{\rm core}\operatorname{diag}(w)\) has Perron root \(936\), and its traces for powers two through six are
\[
(1413554,\ 591381552,\ 884712768482,\ 657466343978960,\ 705395402512082834).
\]
Substituting \(d_k=(\operatorname{tr}M^k-936^k)/1514^k\) and minimizing the quadratic gives the exact certificate
\[
\frac{s^+}{1514^2}\le \min_{u,v\ge0}U(u,v)
=\frac{8776285425422302306149148476352}
       {20850399458138932685636725797297}
<\frac49 .
\]

There is also an unrestricted-weight result near equality: around each of the 1,439 induced complete tripartite supports across these cores, start with equal total weight in the three parts. If the total added cell weight is at most \(1/6000\) of the smallest positive base-cell weight, the exact moment-gap calculation certifies \(U(3,0)\le4/9\), with no ties required among the additions. Thus the evidence favors (3), including near its equality cases; it does not establish a global bound on \(\min U\) wherever deletion fails.
