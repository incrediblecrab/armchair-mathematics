**I have no certified counterexample. The \(n=8\) search can be ruled out without enumeration**, assuming the degree-count and heavy-arc forest bounds in hypothesis 1. This eliminates the proposed smallest case, not the general \(k=3\) analogue. A counterexample at larger order would refute that analogue, not Mader’s \(k=2\) theorem.

**1. Order eight: a matching rules out every candidate.** Use the partition \(A,B\) and counts from hypothesis 1. The three \(A\to B\) arcs are \(a_i\to b_i\), \(1\le i\le3\). Each \(a_i\) misses just one internal outgoing arc, and each \(b_i\) misses just one internal incoming arc; \(a_4\) and \(b_4\) miss none in those respective directions.

The seven \(B\to A\) arcs contain a matching of size three. Otherwise, by Kőnig’s theorem, two vertices cover them all, and deleting those vertices leaves no path from the surviving \(B\) to the surviving \(A\). Fix such a matching and choose a \(B\to A\) arc \(e=b\to a\) **outside** it. I claim \(e\) is deletable.

Suppose instead that deleting \(e\) and a set \(S\) of at most two vertices destroys strong connectivity. Since \(D-S\) was strong, there is a partition \(U,W\) of the surviving vertices with \(b\in U\), \(a\in W\), and no remaining \(U\to W\) arc. Neither \(U=\{b\}\) nor \(W=\{a\}\) is possible: \(b\) originally had four outgoing neighbors and \(a\) four incoming neighbors. Put \(X=U\cap A\) and \(Y=W\cap B\).

- If \(X=Y=\varnothing\), some edge of the fixed \(B\to A\) matching survives \(S\) and crosses \(U\to W\).
- If \(X\ne\varnothing\), then \(W\cap A=\{a\}\): a vertex of \(X\) can miss at most one internal outgoing arc. Similarly, if \(Y\ne\varnothing\), then \(U\cap B=\{b\}\). Thus exactly one of \(X,Y\) being nonempty would give one of the forbidden singleton sides.
- If both are nonempty, then \(|X|+|Y|=8-|S|-2\ge4\). But every vertex of \(X\) misses an internal arc to \(a\), so belongs to \(\{a_1,a_2,a_3\}\); every vertex of \(Y\) similarly belongs to \(\{b_1,b_2,b_3\}\). No index can occur in both sets, because \(a_i\to b_i\) would cross the cut. Hence \(|X|+|Y|\le3\).

This exhausts the cuts. Thus \(D-e\) is still strongly 3-connected, contradicting minimality. The only structural inputs not proved here are the bounds used in the question to obtain the eight-vertex template.

**2. Bipartite construction: use \(k\)-extendability and Hall obstructions.** A classical reference I can identify confidently is M. D. Plummer, *On \(n\)-extendable graphs* (1980). The row-neighborhood inequality in hypothesis 2 is the bipartite \(k\)-extendability criterion. For the zero-cost question, delete all edges joining two degree-\((k+1)\) endpoints and test for a perfect matching. A perfect matching gives the desired contraction; a Hall-deficient row set certifies that **every** contraction of that particular graph has a \((k,k)\) vertex. Requiring the bipartite graph to be edge-minimal is sufficient, but stronger than necessary: for a fixed matching, only nonmatching edges become arcs.

An exact benchmark for **both proposed parameter pairs** is the biadjacency matrix
\[
H=\begin{pmatrix}0_{k\times k}&J_{k\times m}\\ J_{m\times k}&I_m\end{pmatrix},
\qquad m=n-k\ge2k,
\]
where \(J\) is all ones. A nonempty set of upper rows sees \(m\ge2k\) columns, a set of lower rows sees \(k+|U|\), and a mixed set sees all columns. Every edge meets a degree-\((k+1)\) endpoint, so deleting it breaks the criterion on that side. A perfect matching exists by pairing the upper indices with \(k\) lower indices in both directions and using the remaining identity edges. **Every** perfect matching uses exactly \(m-k\) identity edges, because the upper rows and upper columns must all match across the off-diagonal blocks. Thus the exact optimum is **4** at both \((3,10)\) and \((4,12)\). This is a positive-cost control, not a counterexample.

**3. Necklace construction: distinguish interface cuts from internal cuts.** A useful starting family is a directed cycle of bidirected cliques with the prescribed three matching arcs at each interface. After two vertex deletions, every surviving clique is strong and every interface retains an arc, so the necklace is strongly 3-connected. Each interface arc already has the two-other-tails witness from hypothesis 3. For an internal arc \(u\to v\), the exact classical test is directed Menger applied **after deleting that arc**: a \(u\)-to-\(v\) vertex separator of size at most two is precisely a criticality witness. This tests the individual arc even when the internal matrices are shared across blocks; failure after deleting a whole symmetry orbit does not certify any member. I do not know a published necklace family that also achieves the required degree pattern and individual internal-arc minimality.
