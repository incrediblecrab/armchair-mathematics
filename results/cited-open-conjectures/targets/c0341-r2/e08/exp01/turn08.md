REPORT:

**The split-spoke \(B_5\) family is ruled out for every \(k\).** Every admissible labeling of this core admits a \((4k+2:2k)\)-coloring, so its fractional chromatic number is at most \((2k+1)/k\). For \(k=2,3,4\), the computation gives the stronger, unscaled \((2k+1:k)\)-coloring. This excludes the proposed counterexample family, not counterexamples on other cores.

**Exact base computation.** In cyclic order, the separator is \((5,1,6,4)=(a,b,c,d)\). On one side the two adjacent interior vertices see \(abc\) and \(acd\); the other side is the same patch rotated one position. Tightening the two missing separator pairs gives a common six-label boundary metric. For each metric and side labeling, the computation recorded exactly which boundary palette orbits extend, using the endpoint test \(d_e-1\le k-|P_u\cap P_v|\le d_e\). Two sides glue precisely when their orbit sets intersect after rotation.

| \(k\) | Boundary metrics | Metric-indexed ordered gluings covered | Gluings with no common orbit |
|---:|---:|---:|---:|
| 2 | 414 | 104,422,684 | 0 |
| 3 | 1,331 | 5,018,717,325 | 0 |
| 4 | 3,549 | 130,843,309,457 | 0 |

An independent \(k=2\) enumeration, including zero-label contractions, found **43,899,887 admissible label vectors**. Of these, **3,525,780** admit no single cut subtraction of the proposed kind; nevertheless, every one has a \((5:2)\)-coloring.

**Why the base cases suffice.** Write \(x_e=2d_e\) and let \(D\) denote the current degree, initially \(L=2k+3\). By the planar cut-polytope description, \(x\) is a nonnegative combination of cuts of total mass \(D\). Temporarily allow odd coordinates while retaining even coordinate sum around each cycle. For a chordless cycle and an odd binary word \(f\) on it, the normalized slack is
\[
\frac{\sum_{f_e=0}x_e+\sum_{f_e=1}(D-x_e)-D}{2}.
\]
It is integral. Subtracting one unit of cut \(c\) decreases it by the integer height \((\operatorname{dist}(c,f)-1)/2\).

The core has exactly 12 chordless triangles, five chordless quadrilaterals and four chordless pentagons. A positive-support cut respects every tight row. On triangles and quadrilaterals its height is at most one, so only a pentagon row of slack one can block subtraction. It blocks precisely the cuts whose restriction is the complement of its forbidden word.

On one pentagon, two distinct slack-one words have Hamming distance two: their distance times \(D\) is at most \(2(D+2)\), and their distance is even. For \(D\ge4\), exact enumeration of the 16 odd words gives at most five pairwise distance-two words. If there are \(r\) slack-one words, a cut blocked by one has height two there and height one at each of the other \(r-1\). Their combined slack is only \(r\), so the blocked cut mass is at most \(r/(r+1)\le5/6\). Across all four pentagons it is at most \(10/3<D\). Thus **one unit cut can always be subtracted** at degree \(D\ge4\), preserving admissibility, though not necessarily even coordinates.

For odd \(L\ge13\), peel nine such unit cuts. Encode each by seven vertex-membership bits, fixing vertex 7 outside the cut, and append a constant 1. Nine vectors in \(\mathbb F_2^8\) have a nonempty dependent subset. Its size \(t\) is even, hence \(2\le t\le8\), and its cut sum is even on every edge. Add back the unselected cuts: the result is an admissible **even-coordinate** labeling at odd degree \(L-t\ge5\). Iteration reaches \(5,7,9\), or \(11\), covered by Grötzsch’s theorem or the table.

Finally, double every color in the base coloring. For each removed unit cut, add two fresh colors, assigning one to each side. Every vertex gains one color, and \( |P_u\setminus P_v| \) increases by one exactly on crossing edges. Its final value therefore lies in \([2d_e-2,2d_e]\), exactly the doubled endpoint bounds for extending along both replacement paths. Giving each resulting color mass \(1/2\) supplies the requested rational LP witness. The all-\(k\) conclusion follows from this reduction, not from extrapolating the sampled labels.
