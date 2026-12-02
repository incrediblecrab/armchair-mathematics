REPORT:

**No counterexample.** For every \(14\le n\le30\), the exact separator bounds rule out every proposed extension that destroys all two-plane covers. Together with the logged exclusion for two-plane-covered, coloopless primals, this rules out the proposed route in that range. It does not settle Conjecture 7.3 in general.

The binary plane-selection optimization tested 68 common-line deletion profiles and 1,006 disjoint-plane deletion profiles. Selecting planes strictly lowered the free-extension margin at **all 11,866** profile–separator pairs; none reached zero. In the disjoint-plane family, requiring every plane complement to span made the optimum strictly less adverse in 1,203 cases.

The exclusion beyond those explicit profiles comes from a lower bound. Fix a longest old line \(L\) of size \(m\). For each line \(K\), the sets \(H\setminus K\) over planes \(H\supset K\) partition the points outside \(K\). If every plane complement spans, then \(|H|\le n-4\). Minimizing the sign-adjusted flag contribution over these partitions gives a lower bound for each line. I charged the \(n-1\) forced ordinary lines through \(e\) separately, then bounded the remaining contributions by charging pairs across \(L\) and pairs outside \(L\). **All 2,716 rational bounds were strictly positive.** The weakest, normalized by the corresponding uniform value, was
\[
\frac{2756753969808572295966511851}{95401928241051592345589960725}>\frac1{35}
\]
at \(n=30,\ m=22\), for the leading coefficient. This is a lower bound, not an attained minimum. The alternating signs isolate \(\lfloor(n-5)/2\rfloor\) distinct negative roots of \(\Gamma\), its full degree, so \(H^*\) has only negative real zeros.

**Rebuildable adverse case.** For \(n=14\) or \(30\), put \(m=n-5\). Truncate \(U_{2,m}\oplus U_{1,1}\oplus U_{3,3}\) to rank four, labeling the summands \(\{q_0,\ldots,q_{m-1}\},\{a\},\{b_0,b_1,b_2\}\). Add \(e\) on no old line and on exactly six old planes:
\[
\{a,q_{2j\bmod3},b_j\}\quad(0\le j<3),\qquad
\{q_{(i+j)\bmod3},b_i,b_j\}\quad(0\le i<j<3).
\]
Every plane complement has rank four. At \(n=14\), solving \(DH^*=V\) on the actual dual flats gave ascending \(\Gamma\)-coefficients
\[
(253,177799,5767491,27305662,18096575)\quad\text{for free }e,
\qquad
(247,171775,5522835,25924798,17035199)\quad\text{for the six selections}.
\]
The selected extension has 8,500 dual flats; its square-free \(H^*\) has degree nine and Sturm variations \((9,0,0)\) at \((-\infty,0,+\infty)\). At \(n=30\), the same selection has 570,424,604 dual flats, computed in 3,038 symmetry orbits; the square-free degree is 25 and the variations are \((25,0,0)\). The margin erosion is real, but it does not cost a real root.
