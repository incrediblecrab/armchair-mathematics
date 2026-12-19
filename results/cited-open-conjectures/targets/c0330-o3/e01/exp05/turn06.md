REPORT:

**No counterexample was found.** For \(s=4\), the one-block search excluded every strict saving for the six-vertex double-star with \(0\le d\le5\), and for the ten-vertex tree with \(0\le d\le4\), where the core has \(s+d\) vertices. The double-star search used a star-forest core complement and separate masks for the two hubs and their respective leaf pairs. The ten-vertex search allowed an arbitrary core and ten separate masks.

The largest completed ten-vertex case was \(k=6,s=4,n=18\), with conjectured value \(75\). After marking a common \(4\)-clique forced by two leaves in different branches, there were **12,584 core representatives**. None admitted a complete mask assignment with at most \(74\) edges satisfying the necessary common-clique and nonuniversality constraints. A universal vertex cannot give a counterexample here: deleting it reduces to the proved \(s=3\) case.

**Repetition gives a stronger obstruction than the finite search alone.** Let \(q\ge2\) be the number of identical blocks, \(b\in\{6,10\}\) their order, and \(N_i\) the core mask at position \(i\). Every target edge lies in a \(K_{s+2}\), so every missing edge must have a common \(s\)-clique before addition. Applying this to positions in different blocks shows that every \(N_i\cap N_j\), including \(i=j\), contains an \(s\)-clique. Consequently each further block changes the edge excess over the conjectured value by exactly
\[
D=\sum_{i=1}^{b}(|N_i|-s)\ \ge 0.
\]

If every mask is larger than \(s\), then \(qD\ge12\) for the double-star and \(qD\ge20\) for the ten-vertex tree. Neither fits the following exact budgets:

- **Double-star, any \(d\).** If the core complement has \(r\) nontrivial stars, then \(r\le d\), and each star has at most \(d+2-r\) leaves: a missing star edge needs a common \(s\)-clique, of which at most two vertices can come from the block forest. Thus meeting even the equality budget requires
  \[
  qD\le\max_{0\le r\le d}r(d+2-r)-\binom d2+\left\lfloor(5d+1)/6\right\rfloor\le6.
  \]
- **Ten-vertex tree, \(d\le4\).** Fix a core \(s\)-clique \(S\), and put \(X=C\setminus S\). Each \(x\in X\) misses at most \(2+\deg_X(x)\) vertices of \(S\), again by the common-clique test. Summing gives \(qD\le2d+\binom d2+d-\lfloor d/10\rfloor\le18\).

The remaining case, a mask of size exactly \(s\), also cannot save an edge. That mask is a clique \(S\) contained in every mask. An extra core vertex complete to \(S\) cannot have a spoke: two identical copies would give a path of at least seven vertices through that vertex in the common neighborhood of \(S\). Conversely, testing a vertex that misses \(S\) against the tight position forces it to miss exactly one vertex of \(S\) and to have a spoke.

Here is the edge accounting for this case. In a component \(W\) of the extra core with \(h>0\) spoke vertices, the number of spokes per block is at least \(\max(h,2)\): if \(h=1\), its positions must dominate the tree, and neither tree has a dominating vertex. Thus internal edges and spokes, less the \(h\) missing edges to \(S\), contribute at least
\[
|W|-1+q\max(h,2)-h\ \ge\ |W|+1.
\]
The union \(F\) of the components without spokes must itself be \(P_k\)-saturated: a witness for an addition inside \(F\) either has center \(S\), or has a center vertex in \(F\) and hence lies in \(S\cup F\), where the center can be moved onto \(S\). Even below the order threshold of Theorem 2.1, \(F\) falls short of the path formula by at most one edge: exact tree enumeration found only \(K_1,K_2\) as possible tree components below threshold, and two such components fail the between-component addition test. The one-edge credit above covers that deficit; the path formula increases by at most one per added vertex. If there are no spoke components, the graph is already an ordinary \(K_s\)-join.

As a direct check, at \(q=2,s=4,0\le d\le4\), **all 28 double-star and all 52 ten-vertex strict-saving assignments** reaching the final tight-mask test failed saturation. The unperturbed controls attained equality: \(K_4\) joined to two double-stars had **64 edges**, with **56/56** missing-edge additions successful; joined to two ten-vertex trees it had **104 edges**, with **172/172** successful.

This rules out the **identically repeated** double-star construction for every core size in the stated star-forest model, and the identically repeated ten-vertex construction for \(d\le4\), for every \(s\ge4\). The evidence favors the conjecture in these families; it does not settle mixed block types or the conjecture in general.
