REPORT:

The reflection hypothesis holds for both midpoint types. The exact Schur-complement difference is entrywise nonnegative, and it is strictly positive between oppositely oriented singles. Iterating the reflection proves that the complete \(\Delta\)-ary tree minimizes the distance spectral radius. There is no counterexample.

**Exact checks.** For the edge-midpoint test, take the tree with edges \(uv,uc,vc',ua,c'q\), rooted at \(u\). Reflect across \(uv\), pairing \(u\) with \(v\) and \(c\) with \(c'\). The move takes \(q\) to a vacant child \(p\) of \(c\), leaving \(a\) in place. For the vertex-midpoint test, subdivide \(uv\) by \(m\) and attach a leaf \(f\) to \(m\); the reflection now fixes both \(m\) and \(f\). All four trees have maximum degree exactly \(3\).

For each tree I used its shortest-path distance matrix \(D\) and \(x=D^2\mathbf1\). The packed upper bound is \(\max_i(Dx)_i/x_i\); the original lower bound is \(\min_i(Dx)_i/x_i\). The last column is the exact change in the off-diagonal effective entry between the two singles, original minus packed.

| Midpoint | \(n\) | Packed upper bound | Original lower bound | Effective entry difference |
|---|---:|---:|---:|---:|
| Edge | 6 | \(487/45\) | \(510/47\) | \(z^2/(z^2+4z+2)\) |
| Vertex, with fixed branch | 8 | \(836/47\) | \(340/19\) | \(2z^2/(z^2+6z+4)\) |

**Why the sign holds in general.** Write \(\bar j\) for the reflection of a preferred-side representative \(j\), and \(m\) for the midpoint. Then
\[
K_{ij}=d(i,\bar j)-d(i,j)=2\,\operatorname{length}([m,i]\cap[m,j]).
\]
Take the finite union of the paths from \(m\) to all representatives, including intermediate vertices. Ground \(m\), give each edge of length \(\ell\) conductance \(1/(2\ell)\), and let \(L\) be the grounded Laplacian. Its inverse is the common-path matrix above: summing edge resistances along the shared path gives precisely \(K_{ij}\). This includes the initial half-edge when \(m\) is an edge midpoint.

Let \(P_B\) be diagonal with ones at doubly occupied representatives and zeros elsewhere. For every \(z>0\), Woodbury gives
\[
H=K_{SS}-K_{SB}(zI+K_{BB})^{-1}K_{BS}
  =\big[(L+z^{-1}P_B)^{-1}\big]_{SS}.
\]
The matrix being inverted is a positive definite grounded Laplacian with additional nonnegative diagonal. Its inverse is entrywise nonnegative by the discrete maximum principle. In fact it is strictly positive: the preferred-side paths all share their first edge, so deleting the ground leaves a connected tree.

Now set \(z=\rho(\mathrm{packed})\). Eliminate the common principal block \(M\) of doubles and fixed vertices; \(z>\rho(M)\) whenever there is a single. Write \(E_s(z)\) for the effective distance matrix on singles with orientation signs \(s_i\). In normalized symmetric and antisymmetric coordinates on the doubles, the antisymmetric block of \(D\) is \(-K_{BB}\), its coupling to single \(i\) is \(-s_iK_{iB}/\sqrt2\), and its coupling to every fixed vertex is zero. Consequently,
\[
(E_s(z)-E_+(z))_{ij}=\frac{1-s_is_j}{2}H_{ij}\ge0.
\]
If \(w>0\) is the packed Perron vector restricted to singles, then \(E_+(z)w=zw\). Extending \(w\) on the eliminated vertices by \((zI-M)^{-1}D_{MS}w\) gives a vector whose quadratic form for \(D_s-zI\) is \(w^\top(E_s-E_+)w\ge0\). Thus \(\rho(\mathrm{original})\ge z\), strictly for mixed signs. With uniform signs the move is the identity or an isomorphism.

**Termination.** Embed the tree in the infinite \(\Delta\)-regular tree and fix an occupied root \(o\). If a hole \(p\) is shallower than an occupied \(q\), then \(o\) lies on the \(p\) side of their midpoint. The path from \(o\) to \(q\) crosses the midpoint, so the two occupied branch subtrees meet the reflection interface. After identifying the branches, the preferred side becomes their union and the other their intersection. Both are closed under taking ancestors toward the interface, so connectivity—and hence the use of ambient shortest-path distances—is preserved. No moved vertex increases its depth, and \(q\) moves to \(p\). The integer sum of depths strictly decreases until every level before the last is full.

Even the last level can be finished by the **same comparison**. Order the children at every vertex. If a last-level hole precedes an occupied site, their midpoint is their lowest common ancestor. Exchange its two relevant child branches by a reflection pairing those sites, preferring the earlier branch. Full levels remain unchanged; every moved last-level vertex goes to an earlier position. The sum of occupied positions strictly decreases until filling is consecutive. The result is the specified complete tree, reached without increasing the radius. Since equality at each reflection requires an isomorphism, the minimizer is also unique up to isomorphism.
