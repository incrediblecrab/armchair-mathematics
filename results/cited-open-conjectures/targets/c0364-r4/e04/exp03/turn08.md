REPORT:

**No counterexample.** All ten conjugate seed patterns follow the quadratic law \(H(M)=\binom{M+2}{2}\) for every \(t\ge m\). In particular, conjugation changes the \(m=2,\ k=2\) seeds from the linear law to the quadratic one. The paired test also follows the quadratic law on both axes. This rules out the proposed family, not a counterexample elsewhere.

Direct LR tableau enumeration gave \((H(1),H(2),H(3),H(4))=(3,6,10,15)\) for every drop pattern, testing through the stated cutoff and one parameter beyond it at each scale. All 68 fourth-scale counts were 15. In the paired test, \(F(2,2)=6\) selected the quadratic law and \(F(2,3)=F(3,2)=10\), as required.

**Why no later scale can break the pattern.** Write \(u=pt,\ s=pm\), and let \(q\) be the row repetition. At fixed \(s,q\), increasing \(u\) adds a triple of the form \((D,E,D+E)\). Adding its LR tableau row counts injects the old tableaux into the new ones. Thus it suffices to match a lower bound at \(u=s\) with the stable count at \(u\ge sq\).

At \(u=s\), transposition gives \(k+1\) disjoint rectangles of height \(s\) and widths \(qg_i\), where the positive \(g_i\) sum to five. For \(k=2\), start at \(q=1\) with every column filled \(1,\ldots,s\). For each \(j=0,\ldots,s\), replace the rightmost columns of the middle and bottom rectangles by the increasing lists
\[
I_j=\{1,\ldots,s-j\}\cup\{s+1,\ldots,s+j\},
\qquad \{1,\ldots,2s\}\setminus I_j,
\]
respectively. These have the required content \((4^s,1^s)\) and lattice reading words: each distinguished column preserves dominance when added in increasing order to the preceding blocks’ content, and the ordinary columns have lattice prefixes themselves. In middle row \(h\), the count of \(h\) is \(g_2-1+\mathbf1_{h\le s-j}\). Those counts recover the multiplicities of all \(j\)'s in any \(q\)-fold row-count sum, giving **\(\binom{s+q}{q}\) distinct tableaux**. For \(k=3,s=1\), put a single 2 at the right end of any one of the three lower rows and fill the rest with 1’s. The three row counts of 2’s distinguish all \(\binom{q+2}{2}\) sums.

For the matching upper bound, at \(u\ge sq\) a Weyl permutation crossing an unequal-part cut loses at least \(u+1\) in that prefix, exceeding the maximum deficit \(sq\). Only equal-part permutations remain. In the Weyl product for repeated inputs \(a,b\), the exponent of \(1-x_i/x_j\) is then \(\mathbf1_{a_i=a_j}+\mathbf1_{b_i=b_j}-1\). This gives one direct Cauchy kernel between the first and last \(q\) variables and one through each of the \(k-1\) internal plateaus of \(a\). Schur orthogonality contracts each intermediate pair to one direct kernel: every internal plateau has at least \(q\) variables. One-sided blocks contribute only their constant term. Extracting the endpoint determinant weights therefore gives the stable count
\[
\sum_{\alpha_1,\ldots,\alpha_k}
\left(c^{(s^q)}_{\alpha_1,\ldots,\alpha_k}\right)^2.
\]
For \(k=2\), the contributing pairs are precisely complementary partitions in the \(q\)-by-\(s\) rectangle, each with multiplicity one. For \(k=3,s=1\), they are triples of columns whose heights sum to \(q\), again with multiplicity one. Both counts equal the lower bounds. In particular, the paired family has the exact formula \(F(p,q)=\binom{p+q}{q}\) for every \(p,q,t\ge1\).
