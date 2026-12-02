REPORT:

**Both directions of Conjecture 10 are false at \((d,n,p)=(28,55,1)\).** An explicit 28-regular graph \(H\) on 84 vertices has \(\nu(H)=2268\), while every padded graph \(F\cup K_{29}\) with \(F\in R_{28}(55)\) has \(\nu\ge2271\).

**Witness.** Take three cliques \(K_{28}\) with vertices \((i,j)\), where \(i\in\mathbb Z/3\mathbb Z\) and \(0\le j<28\). Add the edges \((i,14+j)(i+1,j)\) for \(0\le j<14\). These edges form a perfect matching, so every vertex has degree 28. Enumerating all unordered vertex triples by their number of edges gave **2268 induced paths** and **9828 triangles**. The path count also follows directly: each vertex centers exactly 27 induced paths, pairing its external neighbor with each internal neighbor.

**Certificate for every padding.** For any \(F\in R_{28}(55)\), its complement \(B\) is 26-regular with 715 edges. For each \(uv\in E(B)\), the number of common \(F\)-neighbors is \(55-2\cdot26+|N_B(u)\cap N_B(v)|\). Counting induced paths by their endpoints therefore gives
\[
\nu(F\cup K_{29})=\nu(F)=2145+3\tau(B).
\]

It remains to certify \(\tau(B)\ge42\). By the triangle-free Andrásfai–Erdős–Sós theorem, a triangle-free graph on \(s\) vertices with minimum degree \(>2s/5\) is bipartite. Since \(26>2\cdot55/5\) and a positive regular bipartite graph has even order, \(B\) contains a triangle \(T\).

1. **If \(B\) contains two vertex-disjoint triangles**, each accounts for at least 21 triangles sharing one of its edges. Indeed, for a fixed \(T\), let \(k_v=|N_B(v)\cap T|\) for the 52 outside vertices. Then \(\sum_v k_v=3(26-2)=72\), so the count including \(T\) is \(1+\sum_v\binom{k_v}{2}\ge1+72-52=21\). No triangle can contain an edge of each of two vertex-disjoint triangles, giving at least **42**.
2. **Otherwise**, \(B-T\) is triangle-free with minimum degree at least \(23>2\cdot52/5\). It is bipartite, with each side of size 23 to 29. Place each vertex of \(T\) opposite a side containing at least 12 of its 24 outside neighbors. For the resulting cut \(X,Y\), regularity gives \(e(X)-e(Y)=13(|X|-|Y|)\). The total order is odd, so there are at least 13 internal edges. At most three lie within \(T\); at least ten join \(T\) to an outside vertex. Each such edge has at least \(12+23-29=6\) common outside neighbors across the cut. Each resulting triangle has a unique internal edge, giving at least **60** distinct triangles.

Thus every padding has at least \(2145+3\cdot42=2271>2268\) induced paths. Base minimizers exist: \(R_{28}(55)\) is finite and contains the circulant with steps \(\pm1,\ldots,\pm14\). **No base minimizer stays minimal after padding, and no minimizer on 84 vertices can be a padding.** Neither conclusion requires \(H\) itself to be optimal.
