REPORT:
No counterexample occurs in the specified cyclic family. Of the 10,800 exponent tuples tested, 4,736 gave finite base loci. None exceeded \(H'_{r-3}(3,4)\), and 270 attained it.

| \(n\) | Tested | Finite | Positive-dimensional on full torus | Positive-dimensional only on boundary | Largest \(\lvert V(W)\rvert-H'_{r-3}\) among finite loci |
|---:|---:|---:|---:|---:|---:|
| 24 | 1,540 | 1,044 | 496 | 0 | \(-3\) |
| 30 | 3,276 | 1,708 | 1,548 | 20 | \(-3\) |
| 36 | 5,984 | 1,984 | 3,886 | 114 | \(0\) |

All 31 nonempty coordinate supports were tested for mixed-support collisions. On each surviving support, the Smith normal form of the exponent differences gave either a rank defect or the exact point count. **Every finite locus had exactly \(n\) full-torus points.** Coordinate faces added at most 3, 4, and 5 points for \(n=24,30,36\), respectively.

**An equality case where the face matters:** take \(n=36\), \(A=(0,1,3,5,12)\), and let \(W\) span the differences of cubic monomials of equal weight modulo 36. The 35 monomials occupy 25 residue classes, so \(r=10\). Exactly two supports survive: the full support has lattice index 36, and \(\{0,4\}\) has index 3. Their points are respectively
\[
\{[1:t:t^3:t^5:t^{12}]:t^{36}=1\},
\qquad
\{[1:0:0:0:s]:s^3=1\}.
\]
Thus \(\lvert V(W)\rvert=39\). The seventh filtered tuple is \((1,1,1,0,0)\), giving \(H'_7(3,4)=27+9+3=39\). The extra orbit closes the gap exactly; it does not produce a strict excess. This rules out the proposed family as a source of counterexamples, without deciding the conjecture in general.
