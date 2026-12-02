**Both directions of Conjecture 10 fail at \((d,n,p)=(28,55,1)\).** The three-clique construction has \(\nu=2268\), whereas every padded graph has \(\nu\ge 2271\). The classical tool that certifies the gap is the triangle-free case of the **Andrásfai–Erdős–Sós theorem** (1974).

Take three copies of \(K_{28}\), indexed by \(i\in\mathbb Z/3\mathbb Z\), each with vertices \(1,\ldots,28\). Add the edges \((i,14+j)(i+1,j)\) for \(1\le j\le14\). These edges form a perfect matching. In the resulting graph \(H\), each vertex centers exactly 27 induced 3-paths: its external neighbor pairs with each of its 27 internal neighbors. Thus \(H\) is 28-regular and \(\nu(H)=84\cdot27=2268\).

For any 28-regular \(F\) on 55 vertices, \(B=\overline F\) is 26-regular with 715 edges. The endpoints of each edge \(uv\) of \(B\) have exactly \(55-52+|N_B(u)\cap N_B(v)|\) common neighbors in \(F\). Counting induced paths by their endpoints gives
\[
\nu(F\cup K_{29})=\nu(F)=2145+3\tau(B).
\]
Here is the certificate that \(\tau(B)\ge42\):

1. A triangle-free graph on \(s\) vertices with minimum degree \(>2s/5\) is bipartite. Thus \(B\) contains a triangle: a positive-degree regular bipartite graph cannot have odd order. For any triangle \(T\), inclusion–exclusion on its three neighborhoods shows that the sum of the common-neighbor counts on its three edges is at least \(3\cdot26-55=23\). Only \(T\) is counted more than once, so at least 21 distinct triangles contain an edge of \(T\). Two vertex-disjoint triangles give disjoint sets of 21, proving the bound in that case.
2. Otherwise \(B-T\) is triangle-free, with minimum degree at least 23 on 52 vertices. The same theorem makes it bipartite, with each side of size between 23 and 29. Place each vertex of \(T\) opposite a side containing at least 12 of its 24 neighbors outside \(T\). For the resulting cut \(X,Y\), regularity gives \(e(X)-e(Y)=13(|X|-|Y|)\). Since 55 is odd, at least 13 edges are internal to the cut. At most three lie within \(T\); at least ten therefore join a vertex of \(T\) to a vertex outside \(T\) on its own side. Each such pair has at least \(12+23-29=6\) common neighbors outside \(T\) across the cut. These give at least 60 distinct triangles, since each has a unique internal edge.

Consequently **every** padded graph loses to \(H\), including the padding of any base minimizer. Conversely, no minimizer on 84 vertices can contain a \(K_{29}\): by regularity that clique would be a component, putting the graph among the excluded paddings. Neither conclusion requires claiming that \(H\) itself minimizes.

Two older techniques also give useful checks on the other hypotheses:

- **Degree 6 — Goodman’s monochromatic-triangle count (1959).** Let \(J\) be the remaining 13-vertex graph and \(b_i\) its boundary degrees, so \(d_J(i)=6-b_i\). Goodman’s identity gives \(\tau(J)+\tau(\overline J)=52+\tfrac12\sum_i b_i^2\). For example, if the two missing edges in the rooted \(K_7\) are disjoint and the four exterior endpoints are distinct, there are no crossing triangles. The root contributes 25 and \(J\) contributes at most 54, so this entire branch misses even the tie threshold of 81.
- **Even base order — clique substitution on cycles.** For a cycle quotient \(C_q\), regularity gives \(w_{i-1}+w_i+w_{i+1}=k\), hence \(w_{i+3}=w_i\) and \(3N=qk\). The proposed range \(2k<N<3k\) leaves only \(q=7,8\), both forcing uniform weight \(a=k/3\). Their induced-path counts are \(7a^3\) and \(8a^3\); the respective padded benchmarks, when the base order is even, are \(4a^3\) and \(5a^3\). Thus neither cycle family can witness strict failure; this does not exclude other quotients.
