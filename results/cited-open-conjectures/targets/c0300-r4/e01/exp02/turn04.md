REPORT:
**No counterexample.** Across all **3,782** nonisomorphic marked patches on at most 10 vertices, every pair can be coupled across every terminal matching at demand \(3/8\). This rules out the proposed obstruction for all **42,921,918** unordered pair-and-matching instances, including self-pairs.

The largest exact patch \(\chi_f\) was \(5/2\), attained by 1,454 markings. For the 12 selected patches, all **468** joins were planar and had **exactly \(\chi_f=5/2\)**: the cut did not reduce the optimal minimum inclusion probability below \(2/5\). Each optimum was certified by rational local distributions and a compatible joint mask table, with a matching integer-weight dual bound checked over all compatible independent-set pairs. The joins had \(\alpha=8\) in 72 cases and \(\alpha=9\) in 396.

The exhaustive \(3/8\) check gave a compact explanation. Assign each vertex three of eight colors, with adjacent vertices receiving disjoint colors. For each color, record the three-bit mask of terminals receiving it. Every patch admitted such an assignment with one of these count vectors, indexed by masks \(0,\ldots,7\), up to terminal permutation:
```
(0,2,2,1,3,0,0,0)
(1,1,2,1,2,1,0,0)
(3,0,0,2,1,1,1,0)
```
For **every** pair of these vectors under **every** terminal permutation, the exact Hall inequalities certify a bijection of the eight colors pairing only disjoint masks. Relabel the colors on one side by that bijection: each global color class is independent, and sampling one uniformly includes every vertex with probability **exactly \(3/8\)**.

The three-edge-cut hypothesis is therefore ruled out at the tested patch sizes. This supports, but does not prove, the conjectured fractional bound for arbitrary triangle-free subcubic planar graphs.
