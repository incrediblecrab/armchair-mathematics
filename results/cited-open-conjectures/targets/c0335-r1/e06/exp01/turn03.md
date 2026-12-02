REPORT:

**The hypothesis holds.** Choose a tree of minimum distance spectral radius and, among ties, minimum Wiener index. It is a prefix from every vertex and every edge midpoint. The diameter argument then forces it to be the complete \(\Delta\)-ary tree. This proves the claimed minimum without needing to prove spectral uniqueness.

**Exact computation.** For \((\Delta,\text{maximum endpoint-depth})=(3,3),(4,2),(5,2)\), midpoint compression strictly reduced both the Wiener index and the distance spectral radius in all \(2{,}040\), \(512\), and \(7{,}231\) nonprefix edge-rooted classes, respectively. All spectral comparisons separated using integer powers through \(D^3\mathbf1\). Independently, among all \(32{,}492\) unrooted trees with \(4\le n\le16\) and \(\Delta\ge3\), exactly \(270\) were prefixes from every vertex. Imposing just the top-wing equality at every edge left exactly the \(91\) complete trees, one per feasible \((n,\Delta)\).

For a reproducible comparison, join two endpoints, give each two children, and give those children leaf counts \((2,1)\mid(2,0)\). Midpoint compression changes this to \((2,2)\mid(1,0)\). Both trees have \(n=11,\Delta=3\). Their Wiener indices are \(156\) and \(154\); the coordinate ratios for \(x=D^2\mathbf1\) certify
\[
\rho(P)\le \frac{5060}{173}<\frac{117}{4}\le\rho(T).
\]
The cross-products differ by exactly one.

**Why midpoint compression works in general.** Put \(q=\Delta-1\). Embed the edge-rooted tree in a host \(H\) consisting of two full \(q\)-ary wings of equal height. Split the joining edge into half-edges but omit the midpoint from the distance matrix. With \(d\) the vector of distances to the midpoint and \(K\) the matrix of shared root-path lengths,
\[
D(H)=d\mathbf1^T+\mathbf1d^T-2K.
\]
The inverse \(L=K^{-1}\) is the grounded Laplacian: each endpoint has conductance \(2\) to ground, and the remaining edges have conductance \(1\).

Write \(t=\rho(T)\), and index levels by endpoint-depth \(j\). Eliminating children in \(B=tL+2I\) gives the pivots
\[
p_j=2+c_jt+qt(1-t/p_{j+1}),\qquad c_0=2,\quad c_{j>0}=1,
\]
with the child term omitted at leaves. Thus \(p_j>t\). If \(a\) is at level \(j\), let
\[
Z_a=\sum_{i\ge j}\left(\prod_{r=j+1}^{i}\frac{t}{p_r}\right)
       \sum_{\substack{v\text{ below }a\\v\text{ at level }i}}z_v ,
\]
including \(a\) itself. The same elimination gives
\[
z^TB^{-1}z=\sum_a Z_a^2/p_j,\qquad
(tI+2K)^{-1}=t^{-1}(I-2B^{-1}),
\]
where each denominator uses the level of \(a\). The half-edges therefore change the endpoint pivot but preserve the positive, depth-only block coefficients.

For a proper occupied subtree, \(M=tI-D(H)\) has exactly one negative eigenvalue and no zero: \(D(H)\) is nonpositive on \(\mathbf1^\perp\), and \(\rho(H)>t\). Extend the Perron vector \(x\) of \(T\) by zeros. Then \(z=-Mx\) is zero on occupied positions, positive on missing positions, and \(z^TM^{-1}z=0\).

Sort \(z\) increasingly at each level in a common lexicographic order. Its zeros now form the prefix \(P\). At level \(j\), the last \(k\) ancestor blocks capture the largest \(kq^{i-j}\) entries at **every** descendant level \(i\) simultaneously. Thus the sorted block totals majorize the old ones, increasing or preserving \(\sum_a Z_a^2\) at each level. The correction \(M^{-1}-(tI+2K)^{-1}\) is unchanged in quadratic form: its columns lie in the span of \((tI+2K)^{-1}\mathbf1\) and \((tI+2K)^{-1}d\), both level-constant, and the correction is symmetric. Hence the sorted vector \(z'\) satisfies \(z'^TM^{-1}z'\le0\).

If \(\rho(P)>t\), the principal block \(tI-D(P)\) already has one negative eigenvalue and no zero. Its Schur complement is therefore positive definite, as is \(M^{-1}\) restricted to the missing positions. This contradicts the inequality for \(z'\ne0\). So **\(\rho(P)\le\rho(T)\)**. Both endpoints stay occupied, and maximum degree is preserved: a level originally containing the \(q\) children of a full parent still fills at least one parent. For a real root the same argument applies off its zero row and column in \(K\), leaving the root fixed; if the root itself has degree \(\Delta\), its degree is unchanged.

**Why one minimizer works for every root.** Let \(m_i\) be the occupied level counts and \(s_a\) the occupied subtree size below host position \(a\). At any level \(j\) with incoming edges, the largest \(k\) subtree sizes sum to at most
\[
\sum_{i\ge j}\min(m_i,kq^{i-j}).
\]
The prefix attains every bound simultaneously. Since \(W=\sum_a\ell_a s_a(n-s_a)\), with incoming edge length \(\ell_a\) constant on each level, compression cannot increase \(W\).

For the chosen least-\(W\) spectral minimizer, equality is compulsory at **any** chosen root or midpoint. Strict convexity of the sum of squares under majorization forces equality in every displayed partial-sum bound. Order positions by decreasing subtree size at each level. Each depth’s contribution must then attain its own bound: if a later block contains a vertex at depth \(i\), every earlier block is full at that depth. Ordering siblings by subtree size consequently makes each occupied level a lexicographic prefix. In particular, the larger midpoint wing has size exactly \(\sum_i\min(m_i,q^i)\), as hypothesized.

**Diameter conclusion.** For diameter \(2h\), two branches at the center \(c\) reach depth \(h\), so its first branch, through \(b\), is full through \(h\). At the midpoint of \(cb\), the \(c\)-wing reaches endpoint-depth \(h\), while the \(b\)-wing reaches only \(h-1\). The \(c\)-wing must come first and be full through \(h-1\). Hence every level before the last about \(c\) is full.

For diameter \(2h+1\), both central wings reach endpoint-depth \(h\), so the first wing, with endpoint \(c\), is full through \(h\). Rooting at \(c\), the opposite branch is the only one reaching \(h+1\), so it comes first. A branch in the full wing reaches \(h\), forcing the opposite branch to be full through depth \(h\) as well. In both cases the last level is already a prefix about \(c\): this is precisely the paper’s complete tree. The path and star cases are immediate.
