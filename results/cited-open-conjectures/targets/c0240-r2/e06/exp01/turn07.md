REPORT:

No counterexample at \(n=31\). The matrix test certified the star size \(2^{31-|B|}\) for **all 2,277,311 affine classes** with \(4\le |B|\le21\). An independent Burnside count matched the number tested at each size. Together with the previously reported results for \(|B|\le3\), \(31-|B|\le9\), and \(n\le30\), this moves the least possible counterexample to **odd \(n\ge33\)**. It does not settle the conjecture in general.

| First successful certificate | Cyclic | Noncyclic |
|---|---:|---:|
| Simultaneous basis (\(s=0\)) | 925,312 | 0 |
| \(s=1\): no edge in \(D\) | 459,192 | 3,080 |
| \(s=2\): no \(4\)-clique in \(D\) | 452,446 | 437,281 |

**Reproducible noncyclic example.** Take \(B=\{2,5,6,7,8,10,11,12,13,14,15,21\}\). With bit \(j\) denoting residue \(j\), span the 15 binary rows \(65815\ll i\), \(0\le i<15\), then retain the words \(x\) for which `popcount(x & 1108798492)` is even. The resulting code has rank 14, and its restriction to each of the 31 translates has rank 12. Direct enumeration gave \(|D|=71\), with **159 edges, 69 triangles, and zero \(4\)-cliques**.

In any occupied coset, subtract one family member from the others. The resulting nonzero differences lie in \(D\) and form a clique: each pair of original members agrees on the translate contained in its intersection. Thus the example allows at most four members per coset, giving \(4\cdot2^{31-14}=524{,}288\), attained by all sets containing \(B\). The hypothesis therefore succeeds as an upper-bound method at this order, with no unresolved class left in the tested range.
