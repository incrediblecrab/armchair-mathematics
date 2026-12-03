REPORT:

No mixed-reflection profile at \(n=8197\) has deficit at least four. Among profiles satisfying the necessary endpoint constraints, the only reflected difference vector that cancels both even moments is \(d_k=0\) for every \(0\le k\le4098\). Thus every possible counterexample at this size would have to satisfy \(F(k)=F(8197-k)\).

The four difference windows modulo \(8191\) and \(2\) left exactly three seven-trit prefixes up to complementation: \(0^7\), \(1^7\), and \((1,0,-1,0,1,0,-1)\). Exhausting their extensions across all 464 prime cuts produced 207,471,289 prefixes at \(r=2606\), which fell to 67 at \(r=2624\). Only the zero and all-one prefixes remained at \(r=4070\). An independent enumeration of the last 28 trits reproduced all 239 final representatives.

For each representative I computed the integer sums \(E_j(d)=\sum_{k=0}^{4098}(-1)^k\binom{8197}{k}(8197-2k)^j d_k\) for \(j=0,2\). The zero vector gave \((0,0)\). Over the other 238 representatives, the products of \(E_0\) and of \(E_2\) were respectively \(261938\) and \(164479\) modulo \(1000003\). Both products are nonzero: **every nonzero survivor failed each even moment separately**. No mixed survivor required Boolean completion.

Together with the reflection-symmetric exclusion in the research log, this establishes \(\Delta(8197)\le3\). It rules out a counterexample at this size, not at every \(n\).
