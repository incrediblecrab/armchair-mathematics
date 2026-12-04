**None of the three proposed families yields a counterexample under the stated edge caps.** Classical saturation, matching, and cyclic difference-counting techniques give family-specific obstructions without enumeration. This is evidence consistent with the conjecture, not a proof for unrestricted hosts.

The pre-paper literature I would use is Erdős–Hajnal–Moon for clique saturation and the clique-join construction, Kászonyi–Tuza, *Saturated graphs with minimal number of edges* (1986), for path saturation, and Gallai’s lemma on maximum matchings for the line-graph search. The exclusions below are deductions from those techniques, not results I am attributing to those papers.

**1. Nearly universal \(K_4\), \((s,k,n)=(4,4,17)\).** The positive control is \(K_4\vee(K_3\cup5K_2)\), with 66 edges. The useful local test is that **every missing pair must have a \(K_4\) in its common neighborhood**: every edge of \(K_4\vee P_4\) belongs to a \(K_6\), including the newly added edge in a repair. This is only a necessary condition, but it already rules out the proposed hosts.

Use the stated no-universal-vertex filter, and write \(p_x=|N(x)\cap C|\) for \(x\in X\). Each \(p_x\le3\), and the exceptions collectively miss every vertex of \(C\), so some \(x\) has \(p_x\le2\). A link vertex with no neighbor in \(X\) must then lie in a triangle of \(L\): a common \(K_4\) with \(x\) needs two adjacent link neighbors, both adjacent to \(x\). Thus at most one vertex per triangle can have no exception neighbor. Moreover, a link isolate needs **two** exception neighbors. If it had just one, \(u\), then for every other exception \(y\) the common \(K_4\) would require \(u\) and \(y\) to see the same triple in \(C\), making that triple universal.

Consequently each component on \(h\) link vertices contributes at least \(3h/2\) edges within \(L\) or from \(L\) to \(X\): an isolate contributes at least 2, a nontrivial star at least \(2h-1\), and a triangle at least 5. Equality requires a \(K_2\) with one exception neighbor per endpoint.

- For \(|X|=2\), this requires at least 17 edges beyond the 50 within \(C\) and from \(C\) to \(L\). The cap is 65.
- For \(|X|=3\), it leaves \(\sum_x p_x+e(X)\le4\). If \(p_x\le1\), then \(N(x)\cap(C\cup X)\) has clique number at most two: a triangle there would require a center vertex adjacent to all three exceptions. Hence \(x\) sees all but at most one link vertex per triangle. If two exceptions have \(p_x\le1\) and there are \(t\) triangles, then \(e(L,X)+e(L)\ge2(10-t)+3t\ge20\), but only 19 edges are available. Otherwise the three \(p_x\)'s are \(0,2,2\), forcing \(e(X)=0\) and equality in the component bound. Now \(L=5K_2\), and a link vertex and any exception it misses have at most three common neighbors.

This excludes the three-exception case **without** the proposed component-order cutoff.

**2. Complements of line graphs, \((4,3,15)\).** Gallai’s lemma gives a short exclusion for every proposed connected base \(B\). A six-edge matching is already impossible: since \(B\) is connected and has more than 12 vertices, an edge leaving the matching’s vertex set gives seven edges with exactly one incident pair, hence a forbidden \(K_7-e\) in the host.

A repair must therefore have shape \(2P_3\cup3K_2\); the other shape, \(P_4\cup4K_2\), contains a six-edge matching. In particular \(\nu(B)=5\). For **each** wedge \(u-v-w\), repair of its incident pair supplies a maximum matching exposing \(u\), and another exposing \(w\): choose either edge of that wedge, one edge of the other wedge, and the three isolated edges. A connected nonstar has every vertex as the endpoint of some wedge, and a star cannot have matching number five. Thus every vertex of \(B\) can be exposed by a maximum matching. Gallai’s lemma says a connected graph with this property is factor-critical, so matching number five would force **11 vertices**, not 15 or 16. The complement-edge budget is not needed.

**3. Two cyclic layers, \((4,6,16)\) and \((4,7,18)\).** The useful circulant technique is to count overlaps of translates of the cross-offset set \(D\). Put \(m=|D|\), and let \(a,b\) be the internal degrees of the higher- and lower-degree layers. Both edge caps imply \(a+b+2m\le16\). A repair needs four centers of degree at least \(k+3\), at least two of which were unaffected by the added edge. Thus the high degree is at least \(k+3\), and the low degree \(b+m\) is at most 7 for \(q=8\), or 6 for \(q=9\). **All repair centers must be high**, even after the addition.

There is a low-layer nonedge in either case. Repairing one of difference \(d\) requires four common high neighbors, so \(|D\cap(D+d)|\ge4\). Summing over differences gives
\[
m(m-1)=\sum_{d\ne0}|D\cap(D+d)|\ \ge\ 4(q-1-b).
\]
For \(q=9\), the right side is at least \(4(m+2)\), impossible for \(m\le6\).

For \(q=8\), the inequality gives \(m\ge5\). Equality \(m=5\) would require \(b=2\) and zero overlap at the two internal adjacency differences, whereas any two five-subsets of an eight-set overlap. Thus \(m\ge6\) and \(a+b\le4\). A high center clique requires \(a\ge3\). If \(a=3\), no further high vertex is common to the clique, and the low layer is a matching plus isolates; adding one low edge cannot create a \(P_6\). If \(a=4\), then \(b=0\): the common neighborhood has at most one high vertex and just one low edge after repair, again insufficient for \(P_6\). This exclusion does not require the aperiodicity filter.
