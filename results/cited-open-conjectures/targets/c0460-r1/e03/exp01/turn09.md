REPORT:
**The statement is true.** Using the paper’s Yang–Lu diameter bound, the deletion argument rules out a minimum-edge counterexample of *any* cycle rank. The key is to sum the changes from all nonbridge deletions and compare that sum with the cost of reattaching the pendant leaves.

**Exact search.** The proposed \(2/9\) deletion bound passed. For \(d=2,\ldots,8\), certified upper bounds had numerators \(2072,2216,2094,2193,2209,2190,2156\) over \(10000\). For \(d\ge9\), the maximum of \((x+y)/2-xy\) on \([0,1/3]^2\) is \(2/9\). Thus four deletions leave positive margin \(\sqrt2-25/18\).

The deletion and radius filters retained 11,592 of 12,096 necklace configurations, 657 of 2,944,676 four-ear configurations, and 10 of 43 higher-rank prism and chain configurations. None had negative margin. The least surviving margin was \(8/\sqrt3-1\): take \(C_4\), give each edge a private common neighbor of its endpoints, and attach one leaf to each new neighbor. The edge-degree multiplicities are \((1,3):4,\ (3,4):8,\ (4,4):4\), so \(R=1+8/\sqrt3\). The eccentricities \(3,4,5\) each occur four times. All 12 nonbridge deletions increase \(R\) without changing radius. Thus **surviving the deletion filter is not itself evidence of failure**.

**Why no counterexample exists.** Suppose \(G\) is a counterexample with the fewest edges. Write \(r=\mathrm{rad}(G)\), \(q=\Delta(G)\), and \(M=R-r+1\). Every nonbridge \(e\) satisfies \(\delta_e:=R(G-e)-R(G)>0\), since deletion cannot lower radius. Also \(r\ge3\), since \(R\ge1\), and \(G\) is not a tree, by Yang–Lu and \(\mathrm{diam}(T)\ge2\mathrm{rad}(T)-1\).

**1. Reduce the bridges.** For a bridge \(ab\), let \(A,B\) be its sides, with root eccentricities \(h_A\ge h_B\). Replace \(B\) by a path of length \(h_B\) rooted at an endpoint. This preserves radius: every eccentricity on \(A\) is unchanged, and the minimum eccentricity on the other side is \(1+h_A\), attained at \(b\), both before and after.

The replacement cannot increase \(R\). For \(h_B=0\) it does nothing. Otherwise, temporarily attach a two-edge tail at \(b\) to \(B\). The resulting diameter is at least \(h_B+2\), so Yang–Lu gives \(R\ge h_B/2+\sqrt2\), exactly the index for the replacement path with the same tail. Switching the external neighbor of \(b\) from degree \(2\) back to \(d_a\) adds to **old minus new** the quantity
\[
(d_a^{-1/2}-2^{-1/2})(d_b^{-1/2}-2^{-1/2})\ge0,
\]
where \(d_a,d_b\) are the original degrees. Unless \(B\) was already an endpoint-rooted path, the replacement uses fewer edges.

Consequently no bridge separates two cyclic sides, and no bridge separates a non-path rooted tree from a cyclic side. Thus \(G\) consists of one bridgeless core \(C\) with pendant paths. Each path has length at most two: extending a nonempty pendant path by two raises radius by at most one (move an old center one step toward the new tip if needed). It raises \(R\) by exactly one if the old length was at least two, and for old length one by
\[
\tfrac12+\tfrac1{\sqrt2}-(1-\tfrac1{\sqrt2})/\sqrt d\ \ge 1,
\]
where \(d\ge2\) is the root degree. Shortening a longer path would therefore preserve failure.

The paths also have distinct roots. If two share a root, delete the shorter tip. Outside the longer branch its tip substitutes for the deleted tip; inside that branch a vertex at distance at least three from the root substitutes, since \(r\ge3\). No remaining eccentricity decreases. Meanwhile reattaching a leaf at current parent degree \(h\) always gains at least
\[
\sqrt{h+1}-\sqrt h\ \ge\ \frac1{2\sqrt q}
\]
in \(R\): the sum of the \(h\) old neighbors’ inverse square-root degrees is at most \(h\). Deleting the tip would again preserve failure.

Strip all pendant tips, then reattach them in any order. Write \(g_v\) for the gain at the path rooted at \(v\), and \(g=\sum_v g_v\). **\(g<1\):** the stripped graph satisfies the conjecture by minimality, and reattaching all tips raises radius by at most one. If there are no tips, \(g=0\).

**2. Sum the nonbridge deletion changes.** Put \(t_d=d^{-1/2}\), \(A_d=t_{d-1}-t_d\). At a core vertex of total degree \(d\) and core degree \(c\), let \(U\) be the sum of \(t_{d_w}\) over its core neighbors, and \(V\) the corresponding sum over its pendant neighbor, zero if absent. Define
\[
 B_v=A_d\big(cV-(d-c)U\big),\qquad
 \beta_d=\tfrac12-(d-1)A_d/t_d
 =\frac{1}{2d(1+\sqrt{1-1/d})^2}\ge\frac1{8d}.
\]
Assigning half the removed edge weight to each endpoint gives the exact identity
\[
 0<\sum_{e\in E(C)}\delta_e=\sum_v B_v-L,
 \qquad L=\sum_v\beta_d t_d U.
\]
Indeed, the direct contribution at \(v\) is \(A_d((c-1)U+cV)-t_dU/2\).

At a length-one root, \(g_v=t_d-A_dU'\), where \(U'\le2U\): each core neighbor has lost at most one incident edge. Since \(2(d-1)A_d\le t_d\),
\[
 g_v-2B_v=t_d-2(d-1)A_d+A_d(2U-U')\ge0.
\]
At a length-two root,
\[
 2B_v\le 2(d-1)A_dt_2\le t_dt_2
 \le t_2-(1-t_2)t_d=g_v.
\]
Elsewhere \(B_v=0\). Hence **\(L<g/2\)**.

**3. Convert the deletion sum into a radius certificate.** Let
\[
 H=\sum_{uv\in E}(t_{d_u}-t_{d_v})^2=n-2R.
\]
For a core edge with degrees \(d\le e\), set \(x=\sqrt{d/e}\). Its contribution satisfies
\[
 \frac{(t_d-t_e)^2}{\beta_d t_dt_e}
 \le 8e\,x(1-x)^2\le \frac{32}{27}q,
\]
because \(\max_{[0,1]}x(1-x)^2=4/27\). Charging each edge only to its lower-degree endpoint gives \(H_{\rm core}\le(32/27)qL\).

Each pendant path contributes at most \((1-t_q)^2\) to \(H\); splitting the difference at \(t_2\) only reduces the sum of squares. Since \(g_v\ge1/(2\sqrt q)\), the same polynomial maximum at \(x=1/\sqrt q\) gives \(H_{\rm pendant}\le(8/27)qg\). Therefore
\[
 H < \frac{32}{27}q\,\frac g2+\frac8{27}qg
   =\frac89 qg < \frac89 q.
\]

Finally, extend the star of a degree-\(q\) vertex to a spanning tree \(T\). It has at least \(q\) leaves, at most two on a diameter path. Thus \(2r\le\mathrm{diam}(T)+1\le n-q+2\), giving
\[
 2M=n-H-2r+2\ge q-H>q/9>0.
\]
This contradicts \(M<0\), ruling out the hypothesized counterexample.
