REPORT:

No counterexample exists at either tested slack \(s=n-p-q=5\) or \(7\). The cut classification holds, and the exact computation gives a stronger result: for every \(p,q\ge2\) at these slacks, the best shifted family with **at most one top type** is obtained from a product by deleting one top trace. The closest residual case was \((n,p,q)=(11,2,2)\): **218 sets versus the product’s 220**, not a gain.

**Exact counts.** Put \(m=(s-1)/2\), \(h=p+q\), and
\[
A_t(i)=\sum_{j=0}^i\binom{t+2i}{j},\qquad
P_i=2A_p(i)A_q(m-i),\qquad M=\max_{0\le i\le m}P_i.
\]
By complement symmetry it suffices to take \(2\le p\le q\).

| \(s\) | Total lower-type weight \(L\) | Pairs with \(2L>M\) | Largest residual \(q\) | Adjacent product ties among residuals | Closest residual, best / \(M\) |
|---|---|---:|---:|---:|---:|
| 5 | \(32+12h\) | 248 | 28 | 0 | \(46/50\) at \(p=q=2\) |
| 7 | \(128+58h+16\binom h2\) | 1,599 | 71 | 53 | \(218/220\) at \(p=q=2\) |

All 1,847 residual pairs had a strict deficit under the one-top restriction, including all 53 adjacent ties. The residual search was finite without an assumed cutoff: \(A_q(m)-L(q,q)\) has nonnegative coefficients after substituting \(q=41+z\) for \(s=5\), or \(q=177+z\) for \(s=7\). Beyond those cutoffs, \(L(p,q)\le L(q,q)\le P_0/2\).

**Why the top classification works.** For types \((x,T,y)\), \((X,U,Y)\), write \(t_d=|T\cap[d]|\), \(u_d=|U\cap[d]|\). The shifted-ideal prefix test requires a cut \(d\in\{0,\ldots,s\}\) satisfying both
\[
t_d+u_d-d\ge x+X,\qquad
s-d-|T|-|U|+t_d+u_d\ge y+Y.
\]
No cut outside the middle block can witness both conditions: its prefix is too short to supply \(p\) common ones, or its suffix too short to supply \(q\) common zeros. For a self-pair, adding the inequalities gives
\[
2(x+y)+2|T\mathbin{\triangle}[d]|\le s.
\]
Thus \(x+y\le m\); at equality \(T=[d]\) and \(d\in\{2x,2x+1\}\).

Against a prefix trace \([r]\), both cut expressions attain their maximum at \(r\): the first is nondecreasing up to \(r\) and nonincreasing thereafter, and the second differs from it by a constant. Hence two top traces \([r],[R]\) coexist exactly when
\[
x+X\le\min(r,R)\le\max(r,R)\le x+X+1.
\]
For equal \(x\), compatibility with both traces forces the disjoint product with cores of lengths \(p+2x\) and \(q+2(m-x)\) and one free bit. For \(X>x\), the only possibility is \(X=x+1\), \(r=2x+1\), \(R=2x+2\). Compatibility with both then forces the one-shared-bit construction: the left core ends at middle position \(2x+2\), and the right core starts there. The adjacent-core shrinking inequality in the research log excludes a gain in this case. This leaves exactly the at-most-one-top problem.

**Replayable upper bound.** For both tested slacks its exact answer is
\[
\boxed{\displaystyle
\alpha_{\le1}(p,q)=
\max_{0\le i\le m}\left(P_i-\binom pi\binom q{m-i}\right).}
\]
The lower bound deletes either one of the two top traces of split \(i\). For the upper bound, make one vertex per self-compatible type, join pairs passing the displayed cut test, and remove every edge between distinct top vertices. Enumerate maximal cliques and record each clique’s counts by \((x,y)\); its cardinality is their dot product with \(\binom px\binom qy\). At \(s=5\), the 62 vertices gave **110 maximal cliques and 76 distinct count vectors**. At \(s=7\), the 300 vertices gave **79,627 maximal cliques and 12,449 distinct count vectors**.

The boxed bound was certified on the entire parameter range, not extrapolated from the residuals. Set \(p=2+a,\ q=2+a+b\). For 75 of 76 and 12,446 of 12,449 vectors respectively, a single deleted-product polynomial minus the clique weight had nonnegative coefficients in the basis \(\binom aj\binom bk\). For the remaining one and three vectors, use consecutive rays from \((1,0),(1,1),(1,2),(1,3),(0,1)\). In each resulting cone, write \((a,b)\) in its two ray coordinates and split each coordinate into \(0\), \(1\), or \(2+z\). On every tile some deleted product dominates, checked by nonnegative forward differences through total degree \(m\).

The hypothesis is therefore effective as an **exclusion**, not as a source of counterexamples. The symbolic top classification applies to every odd slack; the computed clique bound, and hence the conclusion of product optimality here, is for \(s=5,7\), not for the general conjecture.
