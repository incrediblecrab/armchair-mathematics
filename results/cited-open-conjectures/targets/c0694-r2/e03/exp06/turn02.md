REPORT:

The \(n=25\) moment-compression hypothesis is ruled out. The incompatibility graph is complete on all **15,625 moment triples**: every two distinct triples occur after two different ordinary swaps of a single deleted word. Only 300 unordered marker slots are available.

Here is the reproducible certificate. Encode \(a+bz\in\mathbb F_5[z]/(z^2-2)\) by \(a+5b\), and put \(v(x)=(x,x^2,x^3)\). Partition the ordinary labels into
\[
A=(2,3,5,8,11,14,16,19,22),\quad B=(4,7,10,13,17,20,23),\quad C=(6,9,12,15,18,21,24).
\]

1. A swap at \(p,q\) with respective images \(i,j\) changes the moment triple by \(D(p,q;i,j)=(j-i)(v(p)-v(q))\). For each four-element subset of \(A\), enumerate its three pairings \((p,q),(r,s)\) and all ordered distinct images \(i,j,h,l\in A\). Across **1,143,072** configurations, the differences \(D(p,q;i,j)-D(r,s;h,l)\) attained **all 15,624 nonzero triples** and never zero.
2. For \(H=B,C\), enumerate \(M_H=\{\sum_{x\in H}v(x)\pi(x):\pi\in\operatorname{Sym}(H)\}\). The exact sizes were **4,339** and **4,327**, respectively, and \(M_B+M_C=\mathbb F_{25}^3\). Thus, after completing the four prescribed images to any permutation of \(A\), permutations on \(B,C\) can translate both swap outcomes together to realize any prescribed pair with that difference.

For any proposed table, take two distinct triples assigned the same slot. Realize them by the two swaps above, then insert markers \(0,1\) into that slot in the order making the unswapped permutation \(g\) odd. The swaps lift to distinct transpositions \(s,t\) of ordinary positions. Both \(sg\) and \(tg\) are even selected centers, giving two factorizations \(g=s(sg)=t(tg)\). This violates uniqueness for **every** such table. It gives no counterexample to the conjecture and does not decide unrestricted tiling of \(S_{25}\).
