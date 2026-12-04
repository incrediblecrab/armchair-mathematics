REPORT:

**Disjoint spoke sets cannot produce a counterexample.** Adding a hub does lower \(R\) when \(k\ge10\), but for every allowed placement and every \(k\ge3\), the exact bound is \(R-\mathrm{rad}\ge h(\sqrt6-2)>0\). This rules out the family, not a counterexample elsewhere.

**Explicit test:** Label \(C_{40}\) by \(0,\ldots,39\). Join one hub to \(0,2,\ldots,18\) and another to \(20,22,\ldots,38\). The 40 cycle edges have endpoint degrees \((2,3)\), and the 20 spokes have degrees \((3,10)\), giving
\[
R=\frac{40}{\sqrt6}+\frac{20}{\sqrt{30}}<20=R(C_{40}).
\]
The radius drops from \(20\) to **exactly \(4\)**. Vertex \(19\) reaches both hubs in two steps, every even vertex in at most three, and every odd vertex in at most four. Conversely, every path from \(9\) to \(29\) meets \(19\) or \(39\). Each endpoint is at least four steps from either separator vertex: they are in the same bipartition class and have no common neighbor. Thus \(\mathrm{dist}(9,29)\ge8\), certifying the matching radius lower bound.

**All placements:** With \(hk\) nonconsecutive marked sites, direct edge counting gives
\[
R=\frac{N-2hk}{2}+\frac{2hk}{\sqrt6}+\frac{hk}{\sqrt{3k}}.
\]
This is below \(N/2\) exactly when \(k>5+2\sqrt6\), so \(10\) is the first integer giving an index loss.

Extend the disjoint spoke stars to a spanning tree. Its \(h\) hubs retain degree \(k\), so it has at least \(L=2+h(k-2)\) leaves by the tree degree sum. A diametral path omits at least \(L-2\) leaves; hence the tree diameter is at most \(N+h-L+1\). Taking its midpoint gives \(\mathrm{rad}(G)\le (N-h(k-3))/2\). Subtracting yields
\[
R-\mathrm{rad}\ge h\!\left[\left(\sqrt{2/3}-\tfrac12\right)k+\sqrt{k/3}-\tfrac32\right].
\]
The bracket increases with \(k\) and equals \(\sqrt6-2>0\) at \(k=3\).
