REPORT:

**No counterexample: all 340 exact comparisons favored the complete tree.** For \(s=8,9,10,11,12\) leaves, respectively, there were \(2,4,9,17,36\) eligible unlabelled seeds. Each was tested at graft heights \(t=1,2,4,8,16\). The enumeration was exhaustive: deleting the leaves gives a tree on \(s-2\) vertices of maximum degree at most three, and attaching \(3-\deg(v)\) leaves at each core vertex uniquely recovers the seed.

For every leaf count, the smallest normalized gap \((\rho(T)-\rho(C))/n\) decreased at every tested height but stayed positive. The closest case was \(s=11,\ t=16,\ n=1{,}441{,}790\). Its seed has core edges `0-1, 0-5, 0-8, 1-2, 1-4, 2-3, 5-6, 5-7`; attach leaves to bring every core vertex to degree three, then graft a full binary tree of height 16 at each leaf.

The exact certificate for that case is
\[
34{,}505{,}026{,}581
\le \frac{10^9\rho(C)}n
\le 34{,}505{,}026{,}582
< 34{,}538{,}474{,}930
\le \frac{10^9\rho(T)}n
\le 34{,}538{,}474{,}931.
\]
For each tree, \(Q\) is its integer distance-sum quotient on singleton internal seed vertices and one cell per graft per depth. With \(x=Q^8\mathbf1\), the minimum and maximum of \((Qx)_i/x_i\) give the bounds above after scaling and outward rounding. Thus even the closest normalized gap was at least \(33{,}448{,}348/10^9\). The ranking-reversal hypothesis is ruled out for the specified seeds and heights, not for arbitrary trees.
