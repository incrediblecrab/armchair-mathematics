I don’t know a counterexample. **The proposed search at \((3,12,28)\) can be ruled out without SAT:** the degree bound in the question and two small Andrásfai graphs imply \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})\le 28\). This supports the conjectured upper bound; it does not prove equality.

**1. \((3,12,28)\): use \(C_5\) and the eight-vertex Andrásfai graph as successive obstructions.** Here is a direct deduction, rather than a claim that the ordered result appears in the literature. Suppose an avoiding colouring exists, with red graph \(G\). Then \(\alpha(G)\le11\), every degree is at most 11, and the quoted endpoint bound gives
\[
\sum_v(11-d(v))\le2.
\]
Delete the at most two vertices of degree below 11. The remaining graph has minimum degree at least 9 and is nonbipartite: it has at least 26 vertices but independence number at most 11. For a shortest odd cycle of length \(g\) in this graph, every vertex has at most two neighbours on the cycle, by the odd-gap argument in the question. Thus \(9g\le56\), so \(g=5\).

The key is that **all five anchors have degree 11 in the original graph**. They therefore receive 55 neighbour incidences from 28 vertices, each contributing at most two. Exactly one vertex \(x\) sees one anchor; every other vertex sees two. Label the anchors \(p_0,\ldots,p_4\) cyclically, with \(x\) adjacent to \(p_0\). Give a regular vertex type \(i\) if it sees \(p_{i-1},p_{i+1}\), modulo five. Nonadjacent types in \(C_5\), and vertices of the same type, share an anchor and cannot be joined in red.

The red neighbours of \(x\) can only have types \(0,2,3\). Unless \(x\) sees **both** types 2 and 3, the type map extends to a homomorphism \(G\to C_5\) by assigning \(x\) type 1 or 4. That is impossible: the preimages of the five independent pairs of \(C_5\) have total size 56, so one has size at least 12.

Take neighbours \(u,v\) of \(x\) of types 2 and 3 respectively. The five anchors together with \(x,u,v\) form a set \(W\) with independence number at most three: an independent four-set would need two anchors and two nonanchors; the only possible nonanchor pair is \(u,v\), and together they exclude every anchor except \(p_0\). This is the eight-vertex Andrásfai obstruction. Every red neighbourhood is independent, so counting incidences with \(W\) now gives the contradiction
\[
86=8\cdot11-2\ \le\ \sum_{w\in W}d(w)\ \le\ 3\cdot28=84.
\]

**2. \((6,7,33)\): circular complete graphs and forbidden \(0\)-\(1\) matrices.** The red baseline is the independent-triple blow-up of the circular complete graph \(K_{11/2}\): block indices are adjacent at cyclic distance at least two. Vince’s *Star chromatic number* is a classical reference for this family. For the individual-edge repairs, the Füredi–Hajnal forbidden-submatrix viewpoint gives an exact blue-witness test. Across each cut, put left vertices in increasing row order and right vertices in **decreasing** column order. A blue \(\mathrm{AP}_7\) exists exactly when some cut has four selected rows and three selected columns with blue entries at
\[
(1,1),(2,1),(2,2),(3,2),(3,3),(4,3).
\]
All other entries are unrestricted. Each occurrence gives a clause on actual edges without identifying interfaces or assuming the cut is at a block boundary.

**3. \((6,6,27)\): marked-subgraph extension.** McKay and Radziszowski’s classical computation of ordinary \(R(4,5)=25\) is a precedent for extending marked Ramsey graphs by neighbourhoods, not an ordered result. Here, once an outside vertex’s circular gap in a marked pentagon is chosen, exactly **24 of its 32** anchor masks survive the insertion test: the two bracketing bits cannot both be red. This pruning works in both proposed cases without fixing the outside colouring or making the five overlapping witnesses disjoint. For an independent candidate check, if \(A\) is the strictly upper-triangular red adjacency matrix, the exact red \(\mathrm{MC}_6\) count is \(\sum_{i<j} A_{ij}(A^5)_{ij}\): each increasing five-edge path is counted once precisely when its closing edge is red. The blue \(\mathrm{AP}_6\) test is the staircase above with its fourth row removed.

I know no pre-paper construction or checked contradiction settling either \(k=6\) search.
