REPORT:

No counterexample. Every one of the **399,301** nonisomorphic connected marked pieces through 13 vertices had an attainable interval \([L,U]\) meeting \([1/8,1/4]\). Both thresholds are sharp: **333** pieces had \(U=1/8\), and **456** had \(L=1/4\). None crossed either threshold.

The prioritized search found **1,367** marked pieces through 18 vertices with only the terminals of degree two and all other vertices cubic. Every one admitted \(t=1/4\). In a separate census of **169,501** marked pieces through 24 vertices for which \(H+xy\) is 3-connected and cubic, the exact endpoints were determined entirely by short paths: \(L=1/8\) if the terminals had a common neighbor and \(0\) otherwise; \(U=1/4\) if a length-three path joined them and \(3/8\) otherwise. Endpoint attainment was certified by independent-set distributions, not floating-point tolerances.

**One six-vertex graph explains all 789 threshold equalities in the small census.** Let \(T\) consist of the three paths \(0-4-1\), \(0-5-1\), and \(0-2-3-1\). With terminals \(4,5\), its exact interval is \([1/4,3/8]\): every independent set satisfies
\[
|I|\le 2+\mathbf1_{\{4,5\}\subseteq I},
\]
so the required marginals force \(t\ge 6(3/8)-2=1/4\). Add the edge \(5-6\) to a new vertex and instead mark \(4,6\). Their exact interval is \([0,1/8]\), since selecting \(6\) excludes \(5\).

Here are matching attainment certificates. Choose a uniformly random bit position from 0 through 7 and select the vertices whose masks contain that bit. In vertex order, `(112,176,131,76,7,11)` attains the first graph’s lower endpoint; changing the last mask to `7` attains its upper endpoint. For the second graph, append `112` or `52` to the **unchanged** vector to attain \(0\) or \(1/8\), respectively. Every mask has three bits, and adjacent masks are disjoint.

These equalities cannot be pushed to strict violations merely by enlarging these marked examples while preserving feasibility. In the first graph, the exterior can attach only at the adjacent pair \(2,3\), whose joint law is fixed by its marginals. In the second, adding the cofacial edge \(4-6\) exhibits a subdivision of \(K_4\): vertex \(6\) lies on the edge opposite the one containing \(2,3\). No exterior component can therefore attach both at \(6\) and at \(2\) or \(3\). Feasible exterior distributions can be glued to either endpoint certificate by conditioning on the shared pair or singleton.

Thus the observed equality mechanism is exhausted, even for arbitrarily large feasible attachments. The evidence favors the conjectured fractional bound; it does not prove it for general pieces.
