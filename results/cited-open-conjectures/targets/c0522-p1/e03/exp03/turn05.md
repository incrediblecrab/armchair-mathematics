REPORT: The hypothesis is **exhaustively ruled out** at \((k,\nu)=(5,20),(6,22),(8,26)\). Exactly one noncirculant edge-transitive graph meets the degree threshold across all three orders. It is 5-extendable, but deleting any edge preserves 5-extendability. This gives no counterexample to Conjecture 1.1.

| \((k,\nu)\) | Regular complement specifications tested | Noncirculant edge-transitive graphs up to isomorphism | Minimally \(k\)-extendable |
|---|---:|---:|---:|
| \((5,20)\) | 281,546 shift-normalized | 1 | 0 |
| \((6,22)\) | 51,816 ordered, unnormalized | 0 | 0 |
| \((8,26)\) | 182,142 ordered, unnormalized | 0 | 0 |

**Exact certificate for the sole graph.** Take two vertices for each 2-subset of \(\{0,1,2,3,4\}\). Join two vertices exactly when their labels are distinct and intersect. This gives \(T(5)[\overline{K_2}]\), of degree 12. Permuting the five symbols and swapping twins acts transitively on edges. Fix one edge \(uv\).

Let \(p(S)\) count perfect matchings of \(G[S]\), computed by fixing one vertex and summing over its possible partners, with \(p(\varnothing)=1\). Across all **184,756** ten-vertex sets, \(\min p(S)=16\), so there are no complementary-closure failures. Across all **43,758** such sets containing \(u,v\), the exact minimum after deleting \(uv\) is
\[
\min_{S\supseteq\{u,v\}}\bigl[p(S)-p(S\setminus\{u,v\})\bigr]=8,
\]
attained on 22 sets. Sets not containing both endpoints are unchanged. Thus every residual ten-set remains matchable after deletion: there are **zero deletion witnesses**, not merely zero witnesses with a matchable exterior.

**Why the enumeration is exhaustive without a group catalogue.** The degree bound makes \(G\) connected and nonbipartite, so edge-transitivity implies vertex-transitivity. Write \(\nu=mp\) with \((m,p)=(4,5),(2,11),(2,13)\). In a transitive automorphism group, each orbit of a Sylow \(p\)-subgroup has size divisible by \(p\) by the point-stabilizer bound, and has size at most \(\nu<p^2\); hence it has size \(p\). The action on each orbit has image \(C_p\). Its \(m<p\) kernels cannot cover the subgroup, so one automorphism rotates **all** layers of size \(p\). Enumerating cyclic difference masks between and within those layers therefore covers every target complement \(H=\overline G\), whose degree is at most 7.

A disconnected \(H\) must be a union of equal cliques, hence circulant: an internal nonedge could not be equivalent to a pair in different components. In connected \(H\), all nonedges must have the same **positive** number of common neighbors, since some pair is at distance two. No specification at order 22 or 26 passed this test. At order 20, imposing also the vertex-invariant profile of common-neighbor counts on incident edges left two specifications. Exact isomorphism checks identified one as circulant and the other as the graph tested above.
