REPORT:

**The density-or-partition hypothesis is false. The graph that refutes it is not a counterexample to (3): its \(s^+\) is strictly below \(340\), against a threshold of \(400\).**

Take the following eight cells of \(KG(7,2)\), in order, and replace each by an independent set of the indicated size. Join two cells completely iff their point-pairs are disjoint.
\[
E=(01,04,12,23,25,36,45,56),\qquad w=(4,4,5,1,2,8,5,1).
\]
Here \(n=30\) and \(\omega=3\): \(01,23,45\) are disjoint, and four disjoint pairs would require eight points. The minimum degree is \(14>4n/9\). The graph has \(268\) edges, so its density \(2m/n^2=134/225\) exceeds even the cutoff \(16/27\) for its actual chromatic number \(4\).

**No three-partition works.** Enumerating the 1,094 partitions of the eight cells into at most three unlabeled parts gives \(\min(7M-X)=23\) in unnormalized vertex-pair counts. One minimizer has part labels \((0,1,0,2,0,2,1,2)\), with \(M=9\) and \(X=40\). Allowing cells to split only lowers the minimum to **22**. Indeed, the enumeration gives \(\min M=9\); independently rounding each split cell to a part according to its proportions preserves \(M\) in expectation. With 167 nonedges and part sizes \(n_h\),
\[
7M-X=6M+\sum_h\binom{n_h}{2}-167\ \ge\ 54+135-167=22.
\]
Moving one vertex of cell \(25\) from part \(0\) to part \(1\) in the displayed minimizer attains 22.

**Direct spectral check.** For the disjointness adjacency matrix \(B\) on the listed cells, the characteristic polynomial of \(B\operatorname{diag}(w)\) is
\[
(\lambda^3+6\lambda^2-20\lambda-20)
(\lambda^5-6\lambda^4-212\lambda^3-220\lambda^2+2752\lambda-2880).
\]
The remaining 22 adjacency eigenvalues are zero. Exact sign isolation gives four negative roots and one positive root in each interval \((a,a+1)/1000\) for \(a=1476,1978,2976,18007\). Thus
\[
s^+<\frac{339248563}{1000000}<400
=30^2(1-1/3)^2.
\]

The obstruction is not isolated. Throughout the simplex with vertices \((3w+e_i)/91\), the normalized density is at least \(4908/8281>16/27\), and every partition, even with split cells, has normalized \(7M-X\ge 11/507>0\). Yet every rational weighting there satisfies \(s^+/n^2\le357563/828100<4/9\), by interlacing with the blow-up of cell sizes \(3w+\mathbf1\) after common scaling. The two proposed tests therefore miss an entire region where (3) holds; the general inequality remains unresolved.
