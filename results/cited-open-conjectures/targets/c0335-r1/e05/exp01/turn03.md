REPORT:

**The fixed-profile hypothesis is true.** Among trees rooted at a degree-\(\Delta\) vertex with prescribed level sizes, the common lexicographic prefix uniquely minimizes the distance spectral radius up to rooted isomorphism. At \((\Delta,n)=(4,77)\), exact enumeration then proves that the complete tree \(C\) is the **unique unrestricted minimizer** up to isomorphism. No counterexample was found; the comparison between different profiles remains open for general parameters.

**Exact computation at \((4,77)\).** Write \(L_k,U_k\) for the minimum and maximum coordinate ratios \((Dx)_v/x_v\) with \(x=D^k\mathbf1\). The complete profile is \((1,4,12,36,24)\), with \(W(C)=15226\). Since \(\rho\ge 2W/77\), its exact upper bound \(U_3(C)\) excludes every prefix with \(W>15490\).

| Enumeration result | Count |
|---|---:|
| Feasible profiles rooted at a degree-four vertex | 149,605,929,337,561,508,429 |
| Profiles surviving the Wiener cutoff | 2,397 |
| Unrooted prefix classes among survivors | 827 |
| Surviving profiles whose prefix is isomorphic to \(C\) | 8 |

Every one of the 826 surviving non-\(C\) classes was separated at the same power:
\[
U_3(C)=\frac{4648885846}{11554261}
\;<\;
\frac{2900674751}{7205420}
=\min_{P\not\cong C\ \mathrm{surviving}}L_3(P).
\]
The closest **surviving prefix** has profile \((1,4,11,9,25,27)\), \(W=15234\), and certified excess over \(C\) in \([0.236392777300,\,0.236392777301]\). This is not a runner-up claim for unrestricted trees.

The enumeration pruned a partial profile only when **every** completion exceeded the Wiener cutoff. Each nonroot subtree of size \(s\) contributes \(s(77-s)\) for its incoming edge. At a frontier vertex, allowing an arbitrary ternary subtree gives the lower bound \(F(0)=0\), \(F(s)=s(77-s)+\min_{a+b+c=s-1}(F(a)+F(b)+F(c))\). Combining those costs through the fixed prefix gives a lower bound for all its completions.

**Why the profile reduction works.** Embed a realization \(T\) in the full height-\(h\) host \(H\), and put \(t=\rho(T)\). The full-host case is immediate, so assume some vertices are missing. Let \(d\) be the depth vector and \(K_{uv}\) the depth of the lowest common ancestor. Since \(D(H)=d\mathbf1^\top+\mathbf1d^\top-2K\) and \(K\) is a Gram matrix, \(D(H)\) is nonpositive on \(\mathbf1^\perp\). Also \(t<\rho(H)\), so \(M=tI-D(H)\) is invertible with exactly one negative eigenvalue.

Set \(R=M^{-1}\) and \(A=tI+2K\). The columns of \(R-A^{-1}=A^{-1}(A-M)R\) lie in the span of \(A^{-1}\mathbf1,A^{-1}d\), both constant on levels. By symmetry its entries therefore depend only on the two depths. Its quadratic form is unchanged by sorting within levels.

Off the root, \(K^{-1}\) is the grounded Laplacian \(L\), and \(A^{-1}=I/t-(2/t)(tL+2I)^{-1}\). Eliminating children gives
\[
p_h=t+2,\qquad p_j=2+\Delta t-(\Delta-1)t^2/p_{j+1},\qquad
e_{ji}=\prod_{r=j+1}^{i}t/p_r .
\]
Each eliminated child passes \(t/p_{j+1}\) times its accumulated weight to its parent. Thus the term **subtracted** from \(\|z\|^2/t\) in \(z^\top A^{-1}z\) is
\[
\sum_{j=1}^{h}\frac{2}{tp_j}\sum_{|a|=j}
\left(\sum_{i=j}^{h} e_{ji}
       \sum_{\substack{|v|=i\\v\text{ descends from }a}}z_v\right)^2 ,
\]
where \(a\) counts as its own descendant. The coefficient per ordered pair of depths \(i,\ell\) is \(2e_{ji}e_{j\ell}/(tp_j)>0\). The identity was checked exactly on all 484 matrix entries for \((\Delta,h,t)=(3,3,7)\); for example, the coefficient at \(j=1,\ (i,\ell)=(2,3)\) is \(882/177125\).

Extend the Perron vector \(x\) of \(T\) by zeros. Then \(z=-Mx\) is positive exactly on the missing vertices, and \(z^\top Rz=0\). Sort \(z\) increasingly at every level in the same lexicographic order, obtaining \(z'\) supported on the complement of the prefix \(P\). The key point is that any \(k\) depth-\(j\) ancestors cover exactly \(k(\Delta-1)^{i-j}\) depth-\(i\) positions. Their combined weight cannot exceed the sum of that many largest weights. The last \(k\) sorted blocks attain this bound **at every descendant depth simultaneously**. Their weighted block totals therefore majorize the original totals, increasing the sum of squares. Hence \(z'^\top Rz'\le0\).

If \(\rho(P)>t\), the principal block \(tI-D(P)\) already has one negative eigenvalue and no zero. Its Schur complement must be positive definite, so its inverse, the block of \(R\) supporting \(z'\), is positive definite too. This contradicts \(z'^\top Rz'\le0\).

For equality in the sorting step, the ordered block totals must agree at every depth. The \(k\) smallest blocks must then capture the smallest weights at **each** descendant depth, since all \(e_{ji}>0\). Ordering siblings by increasing block total therefore sorts every level: at the first sibling split between two vertices, every weight on the earlier side is at most every weight at the same depth on the later side. Thus the zero set was already a rooted prefix up to isomorphism. Otherwise \(z'^\top Rz'<0\), which persists at a slightly smaller \(t\), giving \(\rho(P)<\rho(T)\). Independently, at order 14 and maximum degrees three and four, exact Perron bounds separated all 3,041 nonprefix rooted classes strictly from their respective prefixes.
