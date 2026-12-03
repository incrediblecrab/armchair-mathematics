**No counterexample to Conjecture 1.1.** The elementary-abelian cover family can be ruled out completely: every connected cover in the proposed 56-vertex family contains an induced \(P_8\). The classical pentagon model also rules out one Hoffman–Singleton symmetry class, including all its single-vertex flips. I do not have a certified conclusion for the other classes or the \(A_5\) family.

**1. Covers of \(K_7\): four fibers suffice.** The relevant classical technique is spanning-tree normalization of voltage graphs, as in Gross and Tucker, *Topological Graph Theory* (1987). The following exclusion is a deduction from that technique, not a result I am attributing to the book.

Normalize the gains at fiber \(0\) to zero. If the gain rank is at least two, some four fibers already have rank at least two. Indeed, two incident edges with independent gains give such a four-set together with \(0\). Otherwise take disjoint edges \(ij,lm\) with independent gains \(a,b\). Every cross-edge between their endpoints must have zero gain: a nonzero gain would be independent of at least one of the two gains it meets. Thus triangles \(ijl\) and \(ilm\) in that four-set have gains \(a\) and \(b\).

On this \(K_4\), quotient the sheet coordinates to rank two if necessary. An induced path in the quotient lifts to an induced path: any chord upstairs would project to a chord downstairs. The binary cycle space of \(K_4\) has dimension three, so the rank-two gain map has exactly one nonzero kernel element, either a triangle or a four-cycle. Here are explicit witnesses in both cases; \(i_x\) denotes vertex \(i\) on sheet \(x\), and \(a,b\) are independent.

| Kernel element | Normalized gains | Induced \(P_8\), in order |
|---|---|---|
| Triangle \(012\) | \(13=a,\ 23=b\); all others zero | \(3_0,\ 0_0,\ 1_0,\ 3_a,\ 0_a,\ 2_a,\ 3_{a+b},\ 0_{a+b}\) |
| Cycle \(01230\) | \(02=a,\ 13=b\); all others zero | \(1_0,\ 0_0,\ 2_a,\ 1_a,\ 3_{a+b},\ 2_{a+b},\ 0_b,\ 1_b\) |

In each row, consecutive sheet differences equal the indicated edge gains and no nonconsecutive pair is adjacent. This also settles the proposed five-fiber screen, including disconnected restrictions: **every table of rank at least two fails the \(P_8\)-free test**. Connectivity of the seven-fiber candidate requires rank three.

**2. Hoffman–Singleton: a five-cop certificate for a whole orbit class.** The classical starting points are Hoffman and Singleton’s Moore graph (1960) and Aigner and Fromme’s girth-five cop lower bound (1984). The latter applies to the original graph, not automatically to its completions.

Use the pentagon–pentagram model: rows \(P_i\) have edges \(j\sim j\pm1\), rows \(Q_k\) have edges \(l\sim l\pm2\), and \(P_{i,j}\sim Q_{k,l}\) iff \(l=ik+j\) over \(\mathbb F_5\). Simultaneously shifting \(j,l\) by one is fixed-point-free of order five, with the ten rows as orbits. Two certificates handle every proposed mask and flip for this automorphism:

- If \(S\) contains a whole row, **any opposite-side row is a dominating five-set**. For example, \(Q_k\) already dominates every \(P\)-vertex. Every \(Q\)-vertex shares a neighbor in the selected \(P_i\) with a vertex of \(Q_k\), so completing those neighborhoods dominates every \(Q\)-vertex too.
- Otherwise, a union of rows with at most one flip is empty or contained in a single row. Choose two other rows on that same side and one opposite-side vertex \(q\). Take four consecutive vertices in the first row ending at its unique neighbor of \(q\), then \(q\), then three consecutive vertices in the second row starting at its unique neighbor of \(q\). This is an induced \(P_8\). No selected center sees any of its vertices except possibly \(q\), so the completion adds no chord.

The same certificates apply to conjugates of this automorphism; I would not assume they cover every fixed-point-free order-five class.

**3. \(A_5\): use subgroup cosets for domination, left translation for evasion.** Put \(B=\{1\}\cup T\). A cheap exact upper certificate is a subgroup \(U\) of order five with \(UB=A_5\): equivalently, \(B\) meets every right coset \(Ug\). Then \(U\) itself is a dominating five-set because \(N[u]=uB\). There are only six such subgroups to try. Failure of all six tests is not a cop lower bound.

For the exact game, left translation lets the robber stay at the identity in the stored states. Retain safe five-cop multisets \(D\) disjoint from \(B\); iteratively delete \(D\) if some legal cop move to \(D'\) leaves **no** \(b\in B\) for which \(b^{-1}D'\) is retained. The identity in \(B\) implements passing. The final initial-placement check is that **every** five-cop multiset \(C\) has some \(r\in A_5\) with \(r^{-1}C\) retained. Inverse pairs are useful for encoding \(T\), but inversion itself is not generally a graph automorphism here. I know no historical result that settles these masks without a path or game certificate.
