REPORT:
**No counterexample: the scalar-invariant affine-quadrilateral family at \(s=15\) fails before signing.** Every candidate block \(B\) has a distinct scalar translate \(gB\) with \(|B\cap gB|\ne 2\). Thus not even one complete block orbit can occur in the proposed biplane; seven were required.

I used \(\mathbb F_{16}=\mathbb F_2[x]/(x^4+x+1)\), enumerating the four-element subsets with XOR zero as affine planes. The 140 planes gave 1,505 partitions into four planes. Choosing one of three undirected cycles on each plane gave 121,905 residual blocks, forming 8,127 orbits of size 15.

For each orbit representative \(B\), I counted the nonidentity scalars \(g\) for which the two edge sets failed the required intersection size. The exact histogram was:

| Number of failing scalars | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Block orbits | 0 | 38 | 128 | 554 | 1,284 | 2,466 | 2,658 | 999 |

There was therefore no 105-block support to submit to Lemma 2.7. This rules out the specified orbit construction, not affine-quadrilateral selections without scalar symmetry or regular antipodal planes of order 15 in general.
