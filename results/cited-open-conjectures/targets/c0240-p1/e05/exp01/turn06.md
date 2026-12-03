REPORT:

No counterexample. **For every \(n\ge7\) and every seven-point complement \(D\subseteq\mathbb Z/n\), the maximum compatible family has exactly 128 holes.** The 128 subsets of one translate of \(D\) attain the bound. Thus the maximum density is \(128/2^n=2^{-|B|}\) in this case. This rules out seven-point complements as a source of counterexamples; it does not settle the conjecture for arbitrary \(B\).

The exact search used an all-modulus enumeration rather than relying on the proposed cutoff of 432. Four equal-step edges of order greater than two give four path templates, with component sizes \((5,1,1),(4,2,1),(3,3,1),(3,2,2)\), or a template containing a 3-cycle or 4-cycle. For each template I enumerated the strata defined by equalities of labelled two-sums modulo one. These equalities determine the number of placements of each hole in a block and the number of distinct eligible holes in the union of an anchor’s blocks. Of **76,620** strata counted across the six templates, only **7,650 points and 139 lines** had an anchor union of size at least 129.

On each surviving line I tested every exceptional three-sum equality and the generic pattern. This suffices because, after moving an anchor point to zero, candidate points have the form \(x_j-x_i\) and their placement shifts have the form \(x_j-x_i-x_k\). Equality between two such shifts is exactly a labelled three-sum equality. The refinement gave **103 affine models** and **263 anchor pools** passing the union bound. Iteratively deleting placement masks whose total compatible weight was below 129 left **34 pools**. Their exact maximum compatible weights were:

| Maximum weight in pruned pool | 91 | 94 | 114 | 115 | 128 |
|---|---:|---:|---:|---:|---:|
| Number of pools | 1 | 3 | 3 | 2 | 25 |

The five surviving models also have short independent certificates. In each row, the integers are seven-bit columns indexed by residue starting at zero. I verified rank seven on **every** translate of \(D\). Coloring a hole by the XOR of its columns therefore distinguishes any two distinct compatible holes: they lie in a common block, where subset XORs are unique.

| \(n\) | \(D\) | Columns |
|---:|---|---|
| 8 | 0,1,2,3,4,5,6 | 1,2,4,8,16,32,64,127 |
| 9 | 0,1,2,3,4,5,6 | 1,2,4,8,16,32,64,55,93 |
| 9 | 0,1,2,3,4,6,7 | 1,2,4,8,16,79,32,64,62 |
| 12 | 0,1,3,4,6,7,9 | 1,2,61,4,8,48,16,32,87,64,46,88 |
| 16 | 0,1,4,5,8,9,12 | 1,2,27,44,4,8,71,63,16,32,74,76,64,127,67,10 |

The remaining cases are covered by the overlap bounds: a private hole confines the family to one block; with only small overlaps the pair-anchor bound is 121; and when only the involution has overlap at least four, an antipodal two-placement anchor gives at most 76 or 102 holes according as the overlap is four or six. Without that anchor the bound is again at most 121. A periodic seven-set is a subgroup coset, so compatible nonempty holes must all lie in one coset. None of these cases can reach 129.
