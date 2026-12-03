REPORT:

The mixed-stride hypothesis is **ruled out for every \(n=6m\), \(m\ge2\)**. The five fibers already contain an \(n\)-point zero sum, regardless of their starts. The singleton is never needed, so all six bits are marked.

I exhaustively counted vectors \(0\le k_i<n/d_i\) with \(\sum k_i=n\) and \(\sum y_i k_i\equiv0\pmod n\) over the admissible height patterns. For \(n=12,18,\ldots,60\), the respective **minimum** counts were \(14,63,156,318,561,903,1357,1945,2677\). As an independent check at \(n=12\), for heights \((0,1,3,7,9)\), starts \((1,0,2,1,0)\), and singleton \((5,2)\), direct squarefree subset counting gave exactly **18,347** zero sums excluding the singleton and **17,877** including it.

The positive minimum holds for all \(m\) by Lemma 2.5. Remove one copy of each of the five heights from the height sequence. Its remaining length is \(2n-5=n-1+(n-4)\), with \(n/2<n-4<n\). If it had no \(n\)-term zero sum, the lemma would force two heights to have combined multiplicity at least \(2n-8\). But the two largest multiplicities sum to only \(n-2<2n-8\).

The resulting count vector uses both strides: the capped half-rows together supply only \(n-2\) points, and the capped third-rows only \(n-3\). Every used fiber is partial in the original set. By Lemma 2.3, selecting \(k_i\) points from such a fiber realizes the entire horizontal coset \(k_i a_i+d_iC_n\). Since \(2C_n+3C_n=C_n\), the horizontal sum can be made zero without changing the height sum. This excludes the whole proposed family, not counterexamples to the conjecture elsewhere.
