REPORT:
**No counterexample in the specified family.** All 378 descending breadth-first trees had strictly larger distance spectral radius than the complete degree-four tree of the same order. The exact mean-row bound excluded 126 candidates, the second-moment bound excluded 127 more, and disjoint rational Perron bounds excluded the remaining 125.

The closest candidate was \((a,j,b,c)=(25,1,1,1)\), at \(n=77\). To reconstruct it, assign degrees in breadth-first order: 24 vertices of degree 4, one of degree 3, one of degree 2, then 51 leaves. The complete comparator has 25 vertices of degree 4 followed by 52 leaves. For each distance matrix \(D\), taking \(x=D^{12}\mathbf1\) and bounding \(\rho(D)\) between the minimum and maximum of \((Dx)_v/x_v\) gives the exact certificate
\[
402.34202676\le \rho(C_{77})\le 402.34202677
<402.46587825\le \rho(T)\le 402.46587826.
\]

The smallest certified gap increased with \(j\): it lay in \([0.12385148,0.12385150]\) for \(j=1\), \([0.18528643,0.18528646]\) for \(j=2\), \([0.81590149,0.81590153]\) for \(j=3\), and \([0.94083664,0.94083668]\) for \(j=4\). Trading leaves for intermediate-degree vertices therefore fails throughout this sweep. That favors the conjecture but does not exclude other realizations of the same degree counts.
