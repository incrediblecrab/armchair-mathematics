REPORT:

The omitted-vertex hypothesis is impossible for every \(k\). The exact chord SAT search returned **UNSAT** at \(n=8\) and \(n=16\) when vertex \(0\) was required to belong to no maximum independent set. Without that requirement, both controls were SAT: independent-set enumeration gave \(\alpha=3\) and \(6\), respectively, with those same sizes attainable through vertex \(0\).

For any vertex \(v\) in a tight example, \(G-N[v]\) is still triangle-free, subcubic, and planar, and has at least \(8k-4\) vertices. The Heckman–Thomas bound therefore gives
\[
\alpha(G-N[v])\ge \left\lceil 3(8k-4)/8\right\rceil=3k-1.
\]
Adding \(v\) yields an independent set of size \(3k=\alpha(G)\) containing it. Thus the proposed weight \(w=1+\mathbf1_{\{v\}}\) has maximum independent weight **exactly \(3k+1\)**, not \(3k\), even without Hamiltonicity. This rules out the proposed certificate; it neither proves nor refutes the fractional bound \(\chi_f(G)\le 8/3\).
