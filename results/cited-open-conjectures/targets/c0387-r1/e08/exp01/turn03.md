REPORT:

**No counterexample in the requested range.** The exhaustive screen retained 55,429 unequal multiplicity assignments on 488 twin-free chordal bipartite cores, with at most five classes per side and \(5\le n\le12\). They produced 13,395 distinct \(h^*\)-polynomials. Every \(\gamma_i\) was nonnegative. More strongly, exact Sturm counts showed that every nonconstant \(\gamma\)-polynomial had only negative real roots, so every tested \(h^*\) was real-rooted. Assignments are counted before quotienting by core automorphisms.

For each 2-connected blowup, I required unit slack at the all-ones vector for every non-coordinate Hall facet. This certifies index \(n\) and numerator degree \(n-1\). I computed every \(\gamma_i\) from weighted class-margin counts through \(k=\lfloor(n-1)/2\rfloor\), then repeated the computation by generating feasible margin pairs as sums of edges instead of testing Hall inequalities.

**Zero was attained, not crossed.** At \(n=12\), exactly 947 of 22,386 assignments had \(\gamma_5=0\). One reproducible family explains how this happens: start with \(K_{n-2,n-2}\), choose two vertex-disjoint edges, and attach a square along each, using two fresh vertices per square. Its numerator is
\[
h^*(t)=(1+t)^2\sum_{j=0}^{n-3}\binom{n-3}{j}^{\!2}t^j.
\]
Indeed, for each square, the two edges joining old to new vertices can be replaced together by the shared old edge and the edge joining the new vertices. After this reduction, the two new vertex margins uniquely determine the three new edge multiplicities. Thus each square multiplies the Ehrhart series by \((1+t)/(1-t)^2\), and the numerator by \(1+t\). At \(n=12\) this gives exactly \(\gamma=(1,72,756,1680,630,0)\).

The asymmetric-blowup hypothesis is ruled out within the tested bounds. This supports the conjecture there, not in general.
