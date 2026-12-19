REPORT:

No counterexample among **41,902 vertex deletions from 1,800 cubic planar parents** of orders 8–24. The exact computation also settles the compatibility question: **at port marginals \(3/8\), selecting all three ports with probability greater than \(1/4\) is the only obstruction.** The other port patterns impose no further constraint.

Of the \(8^4\) ordered mask quadruples, 729 respect the six joining edges, giving 89 distinct histograms. At most one copy can use mask `111`, so the \(1/4\) cutoff is necessary. For sufficiency, the polytope of three-port laws with marginals \(3/8\) and triple probability at most \(1/4\) has exactly 13 vertices. For every vertex, an exact rational mixture of compatible histograms realizes that law. Uniformly translating the four copy indices by XOR gives each copy the prescribed law; sampling its interior conditional on its mask completes the coloring.

| Sharp parent order | Deletions tested | Glued order | Exact \(\alpha\) | Exact \(\chi_f\) |
|---:|---:|---:|---:|---:|
| 16 | 16 | 60 | 24 | \(5/2\) |
| 24 | 24 | 92 | 36 | \(23/9\) |

For both sharp parents, **every deletion admits an optimal patch law that never selects all three ports**. Across the broader search, 41,625 inherited laws passed directly. The other 277 exceeded \(1/4\), but in every case changing the patch law reduced the triple probability to **zero** while retaining coverage \(3/8\). None was a violation.

One rebuildable certificate: take graph6 `OhcAKG?@GD?CC@GB?AOQ@`, delete vertex 0, and assign port bits \(1,2,4\) to vertices \(1,4,7\), respectively. Give patch independent-set masks `36362, 45346, 19508, 25032, 4820` mass \(1/5\) each, with bit \(v\) denoting vertex \(v\). Compatible quadruples `(1,2,6,4)`, `(1,4,1,4)`, `(1,2,6,1)` with masses \(2/5,1/5,2/5\), followed by uniform XOR translation, realize their port law. Every glued vertex has marginal \(2/5\). The patch maxima for port masks 0 through 7 are \((5,6,6,6,6,6,6,6)\), so no glued independent set exceeds 24 vertices. This certifies \(\chi_f=60/24=5/2\).

**The construction cannot produce a vertex-minimal counterexample.** Add a path \(A-X-Y-B\) between any two cofacial ports of one patch. This smaller graph is still planar, triangle-free, and subcubic. In every independent set, the indicators of “both \(A,B\) selected,” “\(X\) selected,” and “\(Y\) selected” sum to at most one. Thus coverage \(3/8\) on the smaller graph forces \(\Pr(A,B\text{ both selected})\le 1-2(3/8)=1/4\). Restricting to the patch and thinning to exact marginals can only decrease the triple probability, so the histogram criterion certifies the four-copy graph. Consequently, any failure of the proposed gluing would already be a failure on one patch plus two vertices. The evidence supports the fractional conjecture, without proving it in general.
