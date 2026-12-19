REPORT:
**No counterexample: the exact maximum is \(31/13\) over all admissible rotation-invariant subdivisions of the icosahedron.** This is \(3/26\) below \(5/2\), so the entire proposed family is excluded at \(k=2\), not just its uniform-weight witnesses. The general conjecture remains unresolved.

The maximum is attained at lengths **\((1,1,5,5,1,1)\)** in the specified order: only the two pentagonal rims are subdivided. Its odd girth is exactly seven: two spokes and one rim path form a 7-cycle. Give each \(u_i,v_i\) weight 2 and every other vertex weight 1. The total is \(W=62\), and the exact maximum independent-set weight is \(M=26\), giving \(W/M=31/13\). A matching rational LP certificate proves the upper bound.

Of the 15,625 length vectors in \(\{1,\ldots,5\}^6\), exactly 8,455 passed the odd-girth test. Only core cycles of three through five edges could violate it. There were 189 parity-minimal admissible vectors, reduced to 68 representatives by symmetry. Their exact optima were:

| \(\chi_f\) | \(2\) | \(43/19\) | \(7/3\) | \(96/41\) | \(33/14\) | \(19/8\) | \(31/13\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Representatives | 6 | 1 | 54 | 1 | 4 | 1 | 1 |

For each representative, the computation checked rational upper-certificate inequalities exactly and matched the bound with integer vertex weights, computing \(M\) by path dynamic programming over the 832 rotation orbits of branch subsets. Rotation averaging preserves the weight optimum. The finite search covers arbitrary lengths: capping a longer path at 4 if even or 5 if odd cannot introduce a 3- or 5-cycle, and every coloring extends when a path is lengthened by two.
