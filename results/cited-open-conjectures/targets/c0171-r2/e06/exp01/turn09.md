REPORT:

**No counterexample. Taking the paper’s Lemma 16 as stated, the one-core reduction gives a computer-assisted proof that \(R\ge\mathrm{rad}\) outside even paths.** The decisive calculation is an incompatibility: a minimum counterexample would have to satisfy \(M<11/2\) for an auxiliary edge sum \(M\), but an exact integer screen leaves only four possible \((n,\Delta,\mathrm{rad})\) triples, and all four satisfy \(R\ge\mathrm{rad}\).

**1. The one-core reduction.** Minimize \(n+m\) among counterexamples. Suppose a bridge \(xy\) has neither side an endpoint-rooted path. Let \(A\), rooted at \(x\), have the smaller rooted depth \(h\); let the opposite depth at \(y\) be \(j\ge h\). Replace \(A\) by an endpoint-rooted path of length \(h\). Eccentricities on the opposite side are unchanged. On the replaced side, before and after replacement, the minimum eccentricity is attained at \(x\) and equals \(j+1\). Thus the radius is unchanged.

Cap \(A\) at \(x\) with a fresh path of length \(L>\max(2,\mathrm{diam}(A))\). The capped graph is simple, connected, and has diameter \(L+h\), so Lemma 16 applies:
\[
R(\widehat A)\ \ge\ (L+h)/2+\sqrt2-1
                  \ =\ R(P_{L+h+1}).
\]
Cancel the common cap. Writing \(d=d_G(x)\) and \(q=d_G(y)\), the actual old-minus-new difference in \(R\) exceeds the capped difference by
\[
(1/\sqrt2-1/\sqrt d)(1/\sqrt2-1/\sqrt q)\ge0.
\]
The replacement strictly reduces order: equality \(|A|=h+1\) would make \(A\) precisely an endpoint-rooted path. The untouched side ensures the result is not a path. This contradicts minimality. As an independent exact check, the diameter bound held on all 995 connected atlas graphs of orders 2–7, and all 6,768 non-endpoint-path rooted cap comparisons were strict.

Consequently, a cyclic minimum has just one nontrivial component \(B\) after deleting all bridges: a bridge between two such components would have cyclic graphs on both sides. Every attachment to \(B\) is a pendant path. A tree minimum has at most one branch vertex by the same bridge argument.

Trimming the terminal leaf of an arm of length at least two saves
\[
1/\sqrt2-(1-1/\sqrt2)/\sqrt d\ \ge\ 1/2,
\]
where \(d\ge2\) is the degree two steps back. Trimming two distinct long arms therefore saves at least one in \(R\), while radius falls by at most one. A single arm of length at least three can also be shortened by two: extending a path tip by two raises radius by at most one, since an old center can move one step toward the tip if it was at maximum distance. Neither operation removes a branch or cycle. Thus **all arms are short leaves except possibly one arm of length two**. In the cyclic case there is at most one short leaf per site: deleting a sibling leaf preserves radius and strictly decreases \(R\). Indeed, adding a leaf at a site of old degree \(k\) costs \(1/\sqrt{k+1}\), and the loss on its old edges is less than half that amount.

This settles the tree case. A reduced branching tree is a star or a star with one edge subdivided. In the latter case its radius is two, and its gap is minimized at hub degree three, where it is
\[
(2+1/\sqrt2)/\sqrt3+1/\sqrt2-2>0.
\]
Paths give the stated exception directly; \(P_2\) has equality.

**2. A deletion budget for the cyclic case.** Write \(r=\mathrm{rad}(G)\), \(w_{uv}=1/\sqrt{d_ud_v}\), and define
\[
M=\sum_{uv\in E}w_{uv}(1/d_u+1/d_v),\qquad h_e=R(G)-R(G-e).
\]
Every core edge has \(h_e<0\): deleting it preserves connectivity and cannot reduce radius, so minimality applies. There is one exception to check: \(G-e\) could be an even path. Then \(G\) is a cycle, or has maximum degree three, at most two leaves, and at most two degree-three vertices. In the latter case
\[
S:=\sum_{uv\in E}(1/\sqrt{d_u}-1/\sqrt{d_v})^2=n-2R
 \le 2(1-1/\sqrt3)^2+6(1/\sqrt2-1/\sqrt3)^2<1.
\]
But \(2r\le n-\Delta+2=n-1\): a spanning tree extending a maximum-degree star has at least \(\Delta\) leaves. Hence this exception is not a violation either.

Here is the accounting that gives the numerical ceiling. Put \(c_d=\sqrt{d/(d-1)}-1\) for \(d\ge2\), \(c_1=0\), and \(W_v=\sum_{u\sim v}w_{uv}\). Summing single-edge deletions exactly gives
\[
M-8\sum_e h_e=\sum_v\eta_{d_v}W_v,\qquad
\eta_d=1/d+8((d-1)c_d-1/2).
\]
Indeed, each retained edge at \(v\) gains \(c_d\) times its weight in each of \(d-1\) deletions there. Now \(\eta_1=-3\), and for \(d\ge2\),
\[
\eta_d=1/d-4/(\sqrt d+\sqrt{d-1})^2<0.
\]
In particular a bridgeless minimum with no attachments is impossible.

Let \(F\) be \(G\) with all **short** leaves removed, retaining the length-two arm if present, and put \(A=R(G)-R(F)\). Let \(C\) be the total weight of the short edges. On \(F\), put \(\alpha_v=c_{d_v}\) at short-leaf attachment sites and zero elsewhere, with degrees taken in \(G\). Define
\[
D_1=\sum_{uv\in E(F)}w_{uv}(\alpha_u+\alpha_v),\qquad
D_2=\sum_{uv\in E(F)}w_{uv}\alpha_u\alpha_v.
\]
Deleting the short leaves individually gives \(\sum_{\rm short}h_e=C-D_1\); deleting them together gives \(A=C-D_1-D_2\). Since \(0\le\alpha_v\le1\), \(D_2\le D_1/2\). The short edges and their leaf rows therefore contribute at most
\[
8\sum_{\rm short}h_e-3C\le5A.
\]

If there is a length-two arm, denote its root-edge and tip-edge weights by \(a,b\), respectively. Its two deletion savings sum to at most \((1-c_2)(a+b)\), since deleting either edge increases the other edge’s weight by the factor \(1+c_2\). Including the inner vertex’s row and the tip’s row bounds the additional contribution by
\[
[8(1-c_2)+\eta_2](a+b)-3b
=\tfrac92a+\tfrac32b
\le \tfrac34(\sqrt6+\sqrt2)<3.
\]
All omitted vertex rows are nonpositive and all core deletion savings are negative.

Finally, removing **all** terminal leaves at once lowers radius by at most one and retains the cycle, so by minimality it saves strictly less than one in \(R\). For short arms only, this says \(A<1\). With a length-two arm it says \(A<1/2\), because trimming its tip in \(F\) saves at least \(1/2\). Thus in both cases
\[
\boxed{M<11/2}.
\]

**3. Exact finite exclusion.** Put \(d=\Delta\). Directly from the edge sums and Cauchy–Schwarz,
\[
n^2\le 2RdM<2rdM:
\]
indeed \(2R\ge\sum_v\sqrt{d_v}/\sqrt d\) and \(M\ge\sum_v1/\sqrt{d\,d_v}\). Also \(r^2>n-1\) by the paper’s lower bound on \(R\), and \(2r\le n-d+2\) by the star-spanning-tree bound.

The metric screen uses a BFS tree rooted at a degree-\(d\) vertex \(z\). Its radius is at least \(r\), so it contains a path \(P\) on \(2r\) vertices. \(P\) has at most two vertices per BFS level, at most three in \(N[z]\), and at most seven in levels 0–3. Select \(w=\max(0,2r-7)\) of its vertices at levels at least four. There are at most \(e=n-d-2r+2\) vertices outside both \(P\) and \(N[z]\).

For a selected \(v\), let \(U_v\) be the maximum degree in its closed neighborhood. A vertex attaining \(U_v\) has its closed neighborhood in three consecutive levels, containing at most six path vertices. Its other neighbors lie outside \(P\cup N[z]\), within two levels of \(v\). Each such extra vertex can be counted by at most ten selected vertices. Hence
\[
\sum U_v\le t:=\min(wd,5w+10e),\qquad
M\ge(n-w)/d+w^2/t,
\]
omitting the last term when \(w=0\). The latter inequality uses the contribution of at least \(1/U_v\) from each selected row of \(M\).

This also bounds the search order without any prior kernel cutoff. We have \(w^2<10M(n-d)\) and \(2r\le w+7\). Substituting in \(n^2<2rdM\), using \(M<6\) and \(\alpha^2(1-\alpha)\le4/27\) for \(\alpha=d/n\), gives \(n<42+18\sqrt n\), impossible for \(n\ge512\).

The last screen uses \(k=2,1,0\). Each vertex row of \(2R+kM\), written as the average over its neighbors, is at least
\[
\min_{1\le j\le d}\left(\frac{2\sqrt{jd}}{j+d}+\frac{k}{\sqrt{jd}}\right).
\]
This follows because the expression on an edge decreases in its larger degree with the smaller one fixed. Thus a triple is excluded if, for one \(k\), **every** integer \(1\le j\le d\) satisfies
\[
(2n)^2[2jd+k(j+d)]^2\ \ge\ (4r+11k)^2jd(j+d)^2 .
\]
This test uses integers only.

For \(3\le n<512\), \(3\le d<n\), the elementary bounds and the \(M\)-window left **8,418 triples**. The squared row test left exactly
\[
(9,3,4),\quad(11,3,5),\quad(12,4,5),\quad(13,3,6).
\]
For the degree-three triples, \(n-2r=1\), there are at most three leaves and at most 19 edges. Using \(1/\sqrt3>4/7\) and \(1/\sqrt2<5/7\) gives \(S<(3\cdot9+16)/49<1\). For \((12,4,5)\) there are at most four leaves and 24 edges, giving \(S\le 1+20(1/\sqrt2-1/2)^2<2=n-2r\). The leaf counts follow from the same spanning-tree bound \(p\le n-2r+2\). Thus none satisfies the necessary strict inequality \(S>n-2r\).

The requested marking experiment agrees with the proof. Among **7,980** bridgeless cores through order eight, 90 had bare gap below one; they supplied 1,405 center-hitting short-leaf markings, of which 337 were inclusion-minimal. None violated or attained equality. The least marked gap was realized by the triangle \(01,12,20\) with leaves \(03,14\): its eccentricities are \((2,2,2,3,3)\), and its degree-pair counts are \((1,3):2,(2,3):2,(3,3):1\), giving the exact positive gap \(2/\sqrt3+2/\sqrt6-5/3\).
