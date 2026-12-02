REPORT:
**\(g(D(28,11))=32\), so \((28,11)\) is not a counterexample.** The distinct-label search failed, but removing the label restrictions produced a 32-cycle.

**Graph certificate.** Over \(\mathbb F_{11}\), start at the all-zero edge and use the 32 coordinate-0 increments \((h,-h)\), where negation is entrywise and
\[
h=(1,4,9,6,6,2,10,10,4,1,1,9,7,3,1,10).
\]
Move the left endpoint first, then alternate. At each move, hold the opposite endpoint fixed and solve (1) for the moving endpoint in order \(i=2,\ldots,28\), copying \(l_2\) to \(l_1\) immediately after computing \(l_2\) and keeping \(r_1=0\). Both endpoints returned to zero. The 32 successive moved vertices were distinct as side-labeled vertices, with no cyclic backtracks. All \(32\cdot27=864\) incidence residuals were zero, including those on the closing edge. This gives the upper bound 32 directly from (1); the paper’s lower bound is \(28+4=32\).

**Search result.** Of all 7,318,080 normalized label cases, 1,622,448 had nonzero rates and 112,624 also satisfied product balance. Requiring the first one, two, three, then four nonleading characteristic coefficients to vanish left 10,288, 896, 96, then **zero** cases. Thus the label restrictions exclude every solution in that family, not every balanced nilpotent Laplacian.

Without those restrictions, the seventh sampled transfer polynomial yielded the rates
\[
a=(3,10,1,1,3,5,10,10),\qquad b=(4,4,5,8,1,7,4,1).
\]
Their products are \(10\) and \(1\), respectively, and the exact characteristic polynomial is \(\det(yI-L)=y^8\) over \(\mathbb F_{11}\). Interleaving \(a,b\) gives the weights that reconstruct \(h\). The Laplacian construction therefore succeeds at this parameter; the general conjecture remains undecided.
