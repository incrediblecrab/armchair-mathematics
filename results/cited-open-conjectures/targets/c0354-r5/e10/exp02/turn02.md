REPORT:

**No counterexample.** For both middle-bit permutations, the exact maximum in the proposed symmetry class is **3,872** at \(n=15\) and **69,192** at \(n=19\). Allowing the transposition admits more orbits but does not improve either maximum.

| \(n\) | Feasible fused orbits (identity / transposition) | Exact maximum, both | Best product | Shortfall |
|---:|---:|---:|---:|---:|
| 15 | 96 / 108 | 3,872 | 4,092 | 220 |
| 19 | 176 / 192 | 69,192 | 71,796 | 2,604 |

**Maximizer and certificate.** Let \(m=(n-3)/2\). Take all sets with left count \(a\le m/2-1\), right count \(b\ge m/2+1\), and arbitrary middle mask \(W\). The right block guarantees two common elements; the left block guarantees two common omissions. Both computed minima are exactly two. The weights are \(8(1+6+15)^2=3{,}872\) and \(8(1+8+28+56)^2=69{,}192\).

The table lists one representative \((a,W,b)\) per selected orbit, grouped by mask. Adjoin the prescribed complement-swap image of each representative; the same list works for either permutation, taking the transposition to swap the two low bits.

| \(n\) | \((a,b)\) with every \(W=0,\ldots,7\) | \((a,b)\) with \(W=0,\ldots,3\) only |
|---:|---|---|
| 15 | \((0,4),(0,5),(1,4)\) | \((0,6),(1,5),(2,4)\) |
| 19 | \((0,5),(0,6),(0,7),(1,5),(1,6),(2,5)\) | \((0,8),(1,7),(2,6),(3,5)\) |

**Optimality within the search class** used no threshold assumption. The search tested both pairwise minima, including within each orbit, then bounded compatible weight by charging integer layers of mutually conflicting orbits. Each compatible family can take at most one orbit per such layer. The identity cases closed at the root; exhaustive branching on residual weights closed the transposition cases in 426 and 1,834 nodes, respectively. This rules out the hypothesis at both sizes, not a counterexample without these symmetries.
