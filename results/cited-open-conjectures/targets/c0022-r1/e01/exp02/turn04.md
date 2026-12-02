REPORT:

**No counterexample exists among binary cubes with two allowed edge weights.** The exact scan tested all 349,504 choices with \(2\le n\le128\). Of these, 85,344 were disconnected, 204,213 had diameter below five, and 59,587 failed distance-regularity. In all **360** remaining cases, the score in (2) was strictly increasing: \(i=d\) was the unique maximizer. No interior distance passed both integer comparisons.

The symbolic two-step counts also close this search for **all** \(n\). Put \(m=n+1\). The only distance-regular cases of diameter at least five have the following profiles:

| Allowed weights | Model | \(u_i(\theta_1)\) | Score in (2) |
|---|---|---|---|
| \(\{1,2\}\); also \(\{2,n-1\}\) for even \(n\) | Even-weight subspace of the \(m\)-cube, with two-bit flips | \(1-4i/m\) | \(i\) |
| \(\{1,n\}\); also \(\{n-1,n\}\) for even \(n\) | Antipodal quotient of the \(m\)-cube, with one-bit flips | \(1-4i(m-i)/(m(m-1))\) | \(i(m-1)/(m-i)\) |

For the first model, append a parity bit: layer \(i\) then has weight \(2i\). A character of weight \(s\) has adjacency eigenvalue \(\binom m2-2s(m-s)\), so weight one realizes \(\theta_1\). For the quotient, the characters have even weight \(s\) and eigenvalue \(m-2s\), so weight two realizes \(\theta_1\). Exactly \(i(m-i)\) coordinate pairs meet a weight-\(i\) representative in one coordinate, giving the displayed cosine. For even \(n\), the involution \(x\mapsto x+(\lvert x\rvert\bmod2)\mathbf1\) gives the two alternative weight pairs.

**Why the scan misses no larger family.** Let \(N_h\) count two-step walks from zero to a fixed vertex of weight \(h\). Distance-regularity requires \(N_h\) to be constant on layer two. Take \(n\ge12\); smaller dimensions were also checked directly on vertices. Write \(r=\max_{w\in\{a,b\}}\min(w,n-w)\). Two steps both of weight \(w\) contribute
\[
U_\ell(w)=\binom{2\ell}{\ell}\binom{n-2\ell}{w-\ell}
\]
to \(N_{2\ell}\). For \(\ell=1,2\), whenever \(U_\ell>0\), the binomial ratio gives
\[
\frac{U_{\ell+1}}{U_\ell}\le
\frac{(2\ell+1)(n-2\ell)}{2(\ell+1)(n-2\ell-1)}<1.
\]

- **Mixed parity:** Cross terms cannot reach even weights. If \(r\ge3\), weights \(2,4,6\) are all reachable in two steps, with strictly decreasing counts. At most one is an edge weight, so two give conflicting counts in layer two. If \(r=2\), the same test requires \(2\) or \(4\) to be an edge weight.
- **Both odd:** If \(r\ge2\), weights \(2,4\) are both in layer two. For gap \(b-a\ge6\), neither count has cross terms, so \(N_2>N_4\). For gaps \(2,4\), respectively, the exact difference is the coefficient of \(x^b\) in \((1+x)^{n-5}\) times \(2x(1+x)(1+x^4)\) or \(2x(1+x^7)\), again positive. Thus \(r\le1\). Both-even pairs are disconnected.

Besides the table, these restrictions leave only complementary pairs \(\{w,n-w\}\) with \(w=1,2\), and the odd-\(n\) pairs \(\{2,n\}\), \(\{n-1,n\}\). For the complementary pairs, weights \(n,2w\) are in layer two but \(N_n-N_{2w}=2\binom nw-2\binom{2w}w>0\). For odd \(\{2,n\}\), the layer-two counts are \(N_4=6\) and \(N_{n-2}=2\). Finally, for odd \(n=2q+1\), the weight-\((n-1)\) generators have just one independent relation (their sum is zero), and the all-ones generator is independent of them. The graph is therefore the folded \(n\)-cube times \(K_2\). Vertices at factor distances \((q,0)\) and \((q-1,1)\) lie in the same layer but have \(q+1\) and zero same-layer neighbors.

Thus the two-weight hypothesis is exhausted. It supports the endpoint conjecture but does not settle it for other distance-regular graphs.
