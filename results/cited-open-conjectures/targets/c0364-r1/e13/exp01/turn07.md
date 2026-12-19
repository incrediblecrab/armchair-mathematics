REPORT:

No counterexample was found among **10,319,859 distinct conjugate ribbon triples** with exact Littlewood–Richardson coefficient three. Every hive fiber had dimension one or two, and **none of the planar fibers contained a relative-interior integer hive**. This rules out the hypothesis in the tested families, not for all ribbons.

Each triple was obtained by transposing all three partitions of a normalized nine-row source ribbon. Area means the number of boxes in the skew diagram. The two ranges below are disjoint.

| Exhaustive source family | Conjugate rank | Dimension 1 | Dimension 2, no interior integer hive |
|---|---:|---:|---:|
| Area 9–23, all positive row lengths | 1–15 | 32,761 | 10,125,026 |
| Area 24–27, every row length at least 2 | 16–19 | 0 | 162,072 |

These are **all-stretch conclusions**, not just doubling checks. Ballot-word enumeration gave the three base tableaux. Their hive differences gave a lower bound on dimension; exact implications among tight rhombus inequalities, or a rationally certified opening LP, supplied the upper bound. In dimension one, the stretching polynomial is fixed by \(F(0)=1\) and \(F(1)=3\), giving \(2M+1\). In dimension two, reciprocity gives the third value \(F(-1)=0\), forcing \(F(M)=\binom{M+2}{2}\).

For a reproducible planar example, take \((\lambda,\mu,\nu)=((8,7,5,0),(8,3,1,0),(9,9,8,6))\). In internal hive coordinates \((h_{1,2},h_{1,3},h_{2,3})\), the rhombus inequalities cut out exactly the triangle with vertices \((17,23,25),(17,24,25),(17,24,26)\). Its edge differences in the last two coordinates are \((1,0)\) and \((1,1)\), of determinant one. Thus its only base integer hives are those three vertices, and its doubled count is six.
