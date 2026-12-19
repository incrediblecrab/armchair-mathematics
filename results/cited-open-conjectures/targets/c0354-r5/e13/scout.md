I don’t have a counterexample. **Hypothesis 3 can be ruled out exactly:** with its prescribed \(X\)-traces, the maximum is \(8370\), which is \(279\) below the balanced product’s \(93^2=8649\). This holds even for arbitrary \(Y\)-sections, without the ten-class symmetry or the high-size menu. Hypotheses 1 and 2 remain undecided here.

**1. Unequal-rank seeds: Katona’s permutation method.** Write a cell as \((a,h,k,d)\) in block order \(P,H,K,Q\). Compatibility with the two seeds gives
\[
2-a\le h\le 5-d,\qquad 2-a\le k\le 7-d.
\]
Only 228 of the 432 cells survive. Permutation averaging gives restrictions on partially occupied cells, not just whole cells. For example, fix \(u\in P\) and take five sets \(\{u,h_i,k_i\}\) with distinct \(h_i\in H\) and distinct \(k_i\in K\). They meet pairwise in just one point. Averaging this literal conflict clique over block permutations gives \(5\rho_{(1,1,1,0)}\le1\). Mixed-cell cliques give rows by the same argument; this row alone is not an exclusion certificate.

**2. Moving splits: self-dual monotone Boolean functions.** There are only **81** maximal intersecting mask collections on five splits. Five are dictators. In every other one, no singleton wins, all four-sets win, and the winning two-sets form a pairwise-intersecting edge set \(E\) of \(K_5\). A triple wins exactly when its complementary edge is not in \(E\). Conversely, every such \(E\) works: two triples always meet, and the only triple disjoint from an edge is its complement.

This gives a direct histogram test. Start with the weight of all masks of size at least three, then add
\[
\sum_{e\in E}\bigl(h(e)-h([5]\setminus e)\bigr),
\]
where \(h\) counts **exact** masks. The 76 possibilities for \(E\) are the empty set, nonempty subgraphs of stars, and full triangles, counting duplicates only once. The triangle is the three-split majority construction. Together with the five dictators this exhausts the window, but without the histograms it gives no numerical deficit.

**3. Adaptive sections: Harper’s cube isoperimetric theorem and shadow counting.** The key bound is that for **three pairwise disjoint \(X\)-omissions**, their three \(Y\)-omission sections have total size at most \(279=3\cdot93\). Indeed, different sections must be cross-2-intersecting. If one exceeds 93, close it upward, obtaining \(93+t\) sets. Its forbidden partners are exactly the radius-one Hamming neighborhood of its bitwise complements. By Harper’s theorem that neighborhood is at least as large as for the terminal simplicial segment of size \(93+t\).

That segment contains all 93 sets of size at least five, already forbidding every partner of size at most four. Its \(t\) extra sets forbid at least \(t/2\) **additional** partners: each added four-set meets four five-sets in exactly one point, with multiplicity at most five; each added three-set likewise forbids three six-sets, with multiplicity at most six. If a smaller set is added, all four- and three-sets are present, forbidding all \(56+28=84>t/2\) five- and six-sets. Thus each other section has size at most \(93-t/2\), proving the bound.

Here is an exact fractional cover applying that bound to all 90 traces. Write \(ab\) for the cell of omissions \(U\) with \((|U\cap S|,|U\setminus S|)=(a,b)\). Choose disjoint representatives of each listed triple and average over permutations within \(S\) and \(X\setminus S\).

| Multiplicity of each triple | Triples of cells |
|---:|---|
| 1 | \((04,20,20)\), \((00,12,12)\) |
| 2 | \((21,11,02)\) |
| 4 | \((03,21,20)\), \((10,12,12)\), \((21,01,02)\) |
| 14 | \((21,11,12)\) |

Disjoint representatives exist because each digit sums to at most four in each triple. Every cell \(ab\) occurs exactly \(\binom4a\binom4b\) times, so after averaging, each literal omission is covered with weight one. The 30 triples give the upper bound \(30\cdot279=8370\). Taking all 93 \(Y\)-omissions of size at least five at every trace attains it. This excludes the prescribed trace family, not the conjecture.
