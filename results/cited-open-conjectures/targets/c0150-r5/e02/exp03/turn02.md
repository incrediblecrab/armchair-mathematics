REPORT:
**No counterexample in the tested family.** All 264 decorated pairs had unequal stable principal specializations. Evaluation at \(q=3\) modulo \(998244353\) separated every pair; \(q=9\) independently separated every pair as well.

Grouping all 32,307 unlabeled base trees by exact Laplacian characteristic polynomial gave **3, 3, 9, 15, 24, and 34** cospectral pairs at orders \(11,\ldots,16\), respectively. Every nonsingleton class had size two. Testing each of the 88 pairs with \(r=0,1,2\) leaves per midpoint gave decorated orders from 21 to 61.

The computation used the full rooted coloring recurrence \(F_T(z)=z\prod_U(S_U-F_U(z))\), with \(S_T=L(F_T)\) and \(L(z^j)=(1-q^j)^{-1}\). Every denominator for \(1\le j\le61\) was invertible at both evaluation points, so each modular mismatch **proves** the two stable series differ. For a reproducible example, take the base trees whose parent lists for vertices \(1,\ldots,10\), rooted at \(0\), are \((0,0,1,2,2,3,4,5,6,6)\) and \((0,0,1,2,2,3,3,4,6,8)\). At \(r=2\), their 41-vertex decorations gave respective \((q=3,q=9)\) residues \((408697890,451570397)\) and \((805727097,852330516)\).

Thus the matching contributions agree as predicted, but the remaining forest contributions separate every tested pair. This rules out the hypothesis in the specified range, not a counterexample to Conjecture 2.11 elsewhere.
