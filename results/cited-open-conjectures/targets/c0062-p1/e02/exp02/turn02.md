REPORT:

No counterexample occurs in the nine requested cases. For the fixed target \(\mu=(3,3,3,2,2,2,1,1)\), all nine normalized coefficients \(C(\lambda,\mu;k)\) are integer polynomials, strictly positive at every degree in the intervals below and zero outside. Across the nine polynomials, **1,423 coefficients are positive and none is negative**.

| Primal source \(\lambda=\sigma'\) | Exact support for \(k\in\{3,6,11\}\) | First three coefficients | Last three coefficients |
|---|---|---|---|
| \((4,4,3,3,2,1)\) | \([3k,\,19k+46]\) | \(2,30,232\) | \(135,16,1\) |
| \((4,4,4,2,1,1,1)\) | \([3k,\,19k+46]\) | \(1,15,116\) | \(134,16,1\) |
| \((4,4,4,3,2)\) | \([4k,\,22k+46]\) | \(1,15,117\) | \(135,16,1\) |

The computation used four-variable horizontal-strip branching and triangular elimination on the union of the three dominance intervals, containing 27 partitions. For each \(\sigma\), it multiplied the resulting monic coefficient \(a_\sigma\) by the integral-form hook product for **\(\sigma'\)** and divided exactly by \((1-t)^{17}\) before inspecting signs.

All nine top coefficients are \(1\), at degree \(k\,n(\lambda')+n(\mu)\), with \(n(\mu)=46\). This rules out the proposed grid as a source of counterexamples and supports Conjecture 1.5 there; it does not settle other \(k\) or shapes.
