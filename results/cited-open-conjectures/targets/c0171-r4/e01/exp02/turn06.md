REPORT:

**No counterexample.** For chorded even Hamiltonian cycles with actual radius loss \(1\le j=k-\mathrm{rad}\le6\), the exact minimum of \(R-\mathrm{rad}\) over all even orders is \((6\sqrt2-5)/4>0\). It occurs on \(C_6\) with chords \((0,2),(2,4),(4,0)\), numbering vertices in cycle order. Every vertex has eccentricity \(2\); the six cycle edges have degree pair \((2,4)\), and the three chords have pair \((4,4)\). Thus \(R=6/\sqrt8+3/4\). This rules out the proposed loss range, not the paper’s unrestricted conjecture.

Of the 90,000 prescribed mutation proposals, 36,011 passed the BFS radius floor. The best sampled \(S-2j\), pooled across the three orders for each successive \(j=1,\ldots,6\), was approximately \(-1.834900,-3.547104,-5.184814,-6.768720,-8.376172,-9.940416\). Allowing more radius loss moved the search farther from a hit.

**Closest genuine multi-hub case at the requested orders:** exhaustive loss-one enumeration gave the same optimum on \(C_{24},C_{48},C_{96}\) when no vertex meets every chord. Add \((0,2),(0,3),(2,4)\). Every eccentricity is \(k-1\). The degree-pair counts for \((2,2),(2,3),(2,4),(3,3),(3,4),(4,4)\) are respectively \(2k-6,1,3,1,3,1\), giving
\[
R-\mathrm{rad}=\frac{-17+9\sqrt2+6\sqrt3+2\sqrt6}{12}\approx0.918267.
\]
Allowing a common hub improves this only to \(0.917450\), attained by deleting \((0,3)\).

The all-orders exclusion did not rely on sampling. Giving each short chord arc weight \(\mathrm{span}-1\), a count of distant vertices on the cycle left by an edge-disjoint arc packing bounded its total weight by \(2j\) for \(n>\max(5j+2,4j+4)\). Above \(6j+1\) as well, each covered run of packing weight \(t\) spans at most \(3t\) cycle edges and has maximum degree at most \(t+2\). Bounding \(S\) run by run with rational enclosures, and using \(\Delta\le2j+2\) at the remaining small orders, gave certified lower bounds on \(R-\mathrm{rad}\) of \(1.294,1.535,1.619,1.592,1.442\) for losses \(2,\ldots,6\). At loss one, only a run on at most seven vertices or two weight-one runs remained for \(n\ge10\); those cases and the orders \(4,6,8\) were checked exactly.
