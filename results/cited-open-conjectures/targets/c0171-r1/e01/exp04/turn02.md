REPORT:

**The leaf certificate rules out both proposed counterexample families for every subdivision length vector:** \(R\ge\mathrm{rad}\) for subdivided \(K_q\) with \(q\ge4\) and for the two-hub rims with \(k\ge10\). This supports the paper’s statement but does not settle it for other graphs.

From the degree sum, \(Q=\sum_{uv\in E}(1/\sqrt{d_u}-1/\sqrt{d_v})^2=n-2R\). A longest path in a spanning tree \(T\) with \(\ell\) leaves omits at least \(\ell-2\) vertices. Its midpoint therefore gives \(2\mathrm{rad}(G)\le\mathrm{diam}(T)+1\le n-\ell+2\). Thus **\(\ell-2-Q\ge0\) certifies \(R\ge\mathrm{rad}\)** without computing any graph distances.

**Subdivided cliques.** Let \(s\) count core edges subdivided at least once and put \(t=\sqrt{2/(q-1)}\). Exactly \(Q=s(1-t)^2\): after the first subdivision, further subdivisions add only degree-\((2,2)\) edges, which contribute zero. Choose a star center incident to at most \(2s/q\) subdivided edges, lift its star, and attach each remaining subdivided edge’s interior from one end. This preserves at least \(q-1\) leaves and gives a distinct interior leaf for each subdivided nonstar edge, so \(\ell\ge\max(q-1,s(1-2/q))\). The exact coefficient gap is
\[
(1-2/q)(1-t^2)-(1-t)^2
=\frac{2t(2-t)(1-t)}{t^2+2}>0.
\]
Hence \(Q\le\ell(1-2/(q-1))\le\ell-2\). Exhaustive checks gave minimum certificate margins \((8\sqrt6-17)/3\) over all \(729\) vectors in \(\{1,2,3\}^6\) for \(K_4\), and \(5\sqrt2-11/2\) over all \(1024\) vectors in \(\{1,2\}^{10}\) for \(K_5\).

**Two-hub rims.** Join the two spoke stars by one rim edge between their groups. This tree has \(2k-2\) leaves; lifting it and hanging the unused segment interiors cannot decrease that count. With \(u=1/\sqrt2,\ v=1/\sqrt3,\ w=1/\sqrt k\), each rim segment costs at most \(2(u-v)^2\) in \(Q\). Each spoke costs at most \((u-v)^2+(u-w)^2\), whether direct or subdivided, since \(w\le v<u\). Summing over the \(2k\) segments of each kind gives
\[
\frac{Q}{2k}\le3(u-v)^2+(u-w)^2\le3-\sqrt6<\frac35.
\]
Thus \(Q<2k-4\le\ell-2\) for every \(k\ge10\), independent of the order of the spoke groups around the rim. Outside these families, a negative certificate margin is inconclusive, not a counterexample.
