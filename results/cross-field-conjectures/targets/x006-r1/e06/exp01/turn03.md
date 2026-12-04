REPORT:
**The two-tier rounding hypothesis is false.** Take three agents, \(L=2\), \(H=3\), and these seven utility columns in arrival order:
\[
(-2,-2,-2),\ (-3,-3,-3),\ (2,2,3),\ (-2,-2,-3),\ (2,3,2),\ (0,0,-2),\ (3,2,2).
\]

Starting from six zero discrepancies, trying all three recipients at every step and discarding states outside \([-2,2]^6\) or containing a row pair \((2,2)\) gives exact frontier sizes **\(1,3,6,2,4,1,1,0\)**. After item 6 the sole state, grouped by agent as \((d_L,d_H)\), is \((0,-1),(-1,0),(-1,2)\). Whichever agent receives item 7, her discrepancy in its tier drops from \(-1\) to \(-3\). Thus every continuation violates the rounding restriction **by giving its recipient too much**, not too little.

**This word is not a counterexample to TPROP1.** The unrestricted disjoint-mask test found **738 of \(3^7=2187\)** maps fair at every prefix for \(L=2,H=3\). Allowing independent ratios \(h_i=H_i/L_i>1\), all 1,053 tested cell triples, including boundary points, admitted a fair map; **690 maps work for every ratio triple simultaneously**. One is \((2,3,3,3,3,3,3)\). Its minimum over nonempty prefixes of \([3(u_i(A_i)+R_i)-u_i(G_t)]/L_i\), where \(R_i\) is the best allowed repair, is respectively \(1,\min\{1,3(h_2-1)\},1\). The proposed rounding route is therefore ruled out; the paper’s unrestricted existence question remains open.
