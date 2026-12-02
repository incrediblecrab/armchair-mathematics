REPORT:

**\(D(22,5)\) has girth exactly \(26\).** The hypothesis that every path fails to complete is false; this parameter pair is not a counterexample to Conjecture 1.

With \(e_1=1\), the search exhausted all \(4^{10}=1{,}048{,}576\) prefixes. For each prefix it tried every nonzero \(e_{12}\), fixed \(e_{13}\) by \(M_1=0\), and rejected \(e_{13}=0\). The counts surviving \(M_1,\ldots,M_j=0\) for \(j=1,\ldots,6\) were respectively **3,355,443; 667,810; 139,100; 26,351; 4,524; 910**. The 910 normalized completions came from 910 distinct prefixes.

One completion is \(e=(1,1,1,1,1,2,3,1,2,2,3,3,4)\). Direct enumeration of its cycle matchings gave integer sums \((25,230,975,1940,1620,400)\), all zero modulo \(5\).

**Graph certificate:** Start at the all-zero edge over \(\mathbb F_5\) and use the increment word \(h\,h\), where \(h=(1,1,1,1,1,1,3,4,4,2,4,3,4)\). Alternate endpoints continuously, left first. Add each increment to coordinate \(0\) of the moving endpoint, hold the other endpoint fixed, and solve (1) in increasing coordinate order, copying \(l_2\) to \(l_1\) immediately and keeping \(r_1=0\). Both endpoints returned to zero. The 26 successive moved vertices were distinct with their sides labeled, and all \(26\cdot21=546\) cyclic incidence residuals were zero, including at the join. This gives a 26-cycle, attaining the paper’s lower bound \(g_{22}=26\).
