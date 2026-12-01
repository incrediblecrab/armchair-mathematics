REPORT:

**H1 is excluded for all three specified parents.** Some hyperplane replacements do increase \(G(-2)\), unlike on the previous parent, but no admissible packing makes it nonnegative. Every resulting dual Chow quartic has four distinct negative real zeros.

| Line sizes | Blocks / packing constraints | Parent \((A,B,C)\) | Parent \(G(-2)\) | Exact maximum \(G(-2)\) | Certified upper bound on \(16G(-1/4)\) |
|---|---:|---|---:|---:|---:|
| \((3,4)\) | 83 / 148 | \((193,2200,1021)\) | \(-123\) | \(-119\) | \(-2613/2\) |
| \((3,5)\) | 94 / 176 | \((244,2734,1252)\) | \(-216\) | \(-190\) | \(-1723\) |
| \((4,5)\) | 107 / 218 | \((329,3598,1617)\) | \(-399\) | \(-371\) | \(-5055/2\) |

**Exact packing certificate.** Write a block type as \((i,j,e)\), the two line-flat ranks and the number of edges in the graphic flat. Discarding a block with \(\Delta_H(-2)\le0\) preserves feasibility and cannot lower the objective. The complete list of positive gains therefore suffices:

- **\((3,4)\):** Only \((0,2,6)\) improves the cut, by \(4\).
- **\((3,5)\):** One \((0,2,6)\) gains \(18\); three \((1,2,6)\) gain \(26\) each. They all contain a common rank-four flat, so the maximum gain is \(26\).
- **\((4,5)\):** The positive types are \((0,2,6),(2,0,6),(1,2,6),(2,2,3)\), with multiplicities \(1,1,4,4\) and gains \(18,4,26,28\), respectively. The only compatible positive pair consists of the first two blocks; its gain is \(22\). Thus a single triangle-type block attains the maximum gain \(28\).

I computed the parent and all 284 single-block corrections by Theorem 4.9 and independently recomputed the quartics by Möbius recursion. The corrections add because a flag uses at most one hyperplane. Exact rational packing bounds also give \(A\ge77,102,150\) and \(C\ge242,321,479\), respectively. Thus one gamma root lies below \(-2\) and the other lies in \((-1/4,0)\). Each gives two distinct negative reciprocal quartic roots via \(t(1+x)^2=x\).

The unequal lines and triangle flats change which block is extremal, but neither separator is lost. This supports Conjecture 7.3 on the tested families; the general conjecture remains open.
