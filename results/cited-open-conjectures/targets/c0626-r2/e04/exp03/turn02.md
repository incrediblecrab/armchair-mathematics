REPORT:

**No counterexample occurs in any of the three perturbations.** For each \(d\), all **6,958,105** tested profiles admit a 30-term zero sum: 21,175 of 21,175 for \(A=4\), and 6,936,930 of 6,936,930 for \(A=5\). This exhausts the nontrivial cases at the conjectured threshold \(30+D(C_5^7)-1=58\): \(A\le3\) permits at most 55 terms, and \(A\ge6\) supplies six disjoint five-copy blocks.

The test is exact. A length-30 selection is zero-sum precisely when its multiplicities modulo five form a word \(u=yV\). For each of the 25 words, let \(w=\sum_i u_i/5\) using least residues, and \(J=\{i:u_i>b_i\}\). The word fits exactly when \(J\subseteq\operatorname{supp}(a)\) and \(0\le6-w\le A-|J|\): after taking the residues, this is the number of five-copy blocks needed versus the number available.

For every perturbation the minimum number of feasible words fell from **14** at \(A=4\) to **1** at \(A=5\), but never to zero. Independent indexed generating-product counts for two profiles attaining those minima were:

| \(d\) | \(N_{30}\) for \((24,4,4,4,4,4,4,4,4,2)\) | \(N_{30}\) for \((29,4,4,4,4,4,4,4,1,0)\) |
|---|---:|---:|
| \((0,0)\) | 635,620,009,984 | 19,928,039,040 |
| \((0,1)\) | 623,144,603,904 | 26,059,743,360 |
| \((2,1)\) | 155,636,550,144 | 119,130,255,360 |

The multiplicities use the stated column order, \((1,t)\) then \((2,t)\), with \(t=0,\ldots,4\). These indexed counts are examples, not claimed minima. The capacity-obstruction hypothesis is ruled out for these supports at \(k=6\); the unrestricted conjecture is not decided.
