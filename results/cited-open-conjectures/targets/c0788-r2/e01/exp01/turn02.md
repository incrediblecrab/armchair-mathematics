REPORT:

**The punctured two-graph CRT family yields no counterexample.** At \(n=15\), all \(100\cdot3125=312{,}500\) normalized graph pairs contained a 15-point zero sum. The exact minimum was **69,423** such subsets; the maximum was **593,328**.

With the puncture at \((j,r,t)=(1,0,0)\), I counted distinct subsets in each row by cardinality and residue \((\sum r,\sum a_j(r),\sum t)\), then matched opposite residues. For \(3,6,9,12\) points from row 1, respectively, the numbers of graph pairs admitting a match were \(312{,}440,\ 312{,}480,\ 312{,}480,\ 312{,}420\). One minimizer, listing values in order \(r=0,\ldots,4\), was
\[
a_0=(0,0,0,0,1),\qquad a_1=(1,0,0,0,0).
\]
Its counts were \(190+44{,}041+25{,}172+20=69{,}423\), independently confirmed by a subset count directly on its 29 distinct points in \(C_{15}^2\).

The computation also gave \(7X=C_5^2\) for **all 100** normalized row-0 graphs \(X\). Thus \(mX=C_5^2\) for every \(m\ge7\), by padding with a fixed label. For any admissible odd \(m\ge7\) coprime to 5, let \(T\) be the full row-0 label sum and \(b\) an intact row-1 fibre label. Remove \(m\) row-0 points with labels summing to \(T+mb\), then insert the whole fibre at \(b\). Each removal multiplicity is at most \(m\) and can use distinct opposite \(t\)-pairs, plus \(0\) for odd multiplicity. The resulting \(5m\) distinct points sum to zero in both CRT factors.

This excludes the family, not counterexamples to the conjecture outside it.
