REPORT:

**No counterexample: the switching hypothesis is ruled out for all batch sizes, both switch states, and every choice of bridge roots.** The four-vertex matching cut is ruled out as well. Switching can strictly lower \(R\) at fixed spectrum, and the gap can tend to zero, but it does not change sign in this family.

**Exact fixed-spectrum test.** Take each \(X_i\) to be a singleton, one vertex in each of the three batches, and one full-neighborhood vertex \(v\). Bridge two copies at \(v\). Put \(F(x)=x^2(x+2)^2(x-1)\). The half and root-deleted adjacency polynomials, before or after switching, are
\[
p=F(x)(x+1)(x^2-4x-9),\qquad h=F(x)(x^2-3x-6).
\]
Indeed, the unswitched half is the join of \(K_2\) with two triangles joined by a matching; deleting \(v\) removes one universal vertex. The bridge polynomial is \(p^2-h^2\). By the even/odd split and rank-one interlacing, \(\lambda_2\) is the largest root of \(p+h\), namely the root of \(x^3-2x^2-16x-15\) in \((27/5,11/2)\).

With both halves original or both switched, summing edge weights at the **final** degrees gives, respectively,
\[
\begin{aligned}
R_o&=\tfrac18+2\left(\tfrac95+\tfrac1{\sqrt{56}}+\tfrac6{\sqrt{40}}+\tfrac6{\sqrt{35}}\right),\\
R_s&=\tfrac18+2\left(\tfrac{11}{10}+\tfrac3{\sqrt{24}}+\tfrac6{\sqrt{30}}
+\tfrac1{\sqrt{32}}+\tfrac3{\sqrt{48}}+\tfrac3{\sqrt{40}}\right).
\end{aligned}
\]
Bounding each radical term between adjacent multiples of \(10^{-4}\) by squaring gives
\[
\lambda_2+1<\tfrac{13}{2}<\tfrac{79}{10}<R_s<\tfrac{791}{100}<R_o.
\]

**Certificate for the full family.** Write \(S_-(A)=\sum_{\lambda_i<0}\lambda_i^2\). Negative squared Rayleigh quotients on any orthonormal collection of test vectors sum to at most \(S_-(A)\): for a unit vector with negative quotient, \((u^\top Au)^2\le u^\top A_-^2u\), where \(A_-\) is the negative part in absolute value. Thus certificates supported on disjoint halves **add regardless of the cross edges**. It suffices to certify \(S_-(A)\ge 2\lambda_2+1\), since then
\[
2m\ge\lambda_1^2+(\lambda_2+1)^2\ge2\lambda_1(\lambda_2+1),\qquad \lambda_1R\ge m.
\]
In particular \(S_-(A)\ge n-1\) suffices: for \(\lambda_2>0\), each sign support of a \(\lambda_2\)-eigenvector has at least \(\lambda_2+1\) vertices, by looking at its extremal coordinate. For \(\lambda_2\le0\), \(R\ge1\) already suffices.

For a **clique-batch half** \(H\), let \(a=|X_i|\) and choose two outside vertices from distinct nonempty batches. Their normalized difference and the normalized difference of their neighborhood indicators in \(X\) are zero-sum vectors on their respective cliques. Their adjacency compression is exactly
\[
\begin{pmatrix}-1&\sqrt a\\ \sqrt a&-1\end{pmatrix}
\]
because the neighborhoods differ on \(2a\) vertices, before or after switching. There are another \(|H|-4\) orthonormal clique-supported zero-sum directions orthogonal to these, each with quotient \(-1\). Hence
\[
S_-(H)\ge |H|-4+(1+\sqrt a)^2\ge |H|.
\]

For an **independent-satellite half**, let the clique core have order \(k\) and let there be \(s\ge2\) satellites. Project their neighborhood columns off the constant core vector. Each projected column has squared norm \(d(k-d)/k\ge a\), since both \(d\) and \(k-d\) are at least \(2a\). For each nonzero singular value \(\sigma_i\) of these columns, the compression pairs a core and satellite direction in the block \(\left(\begin{smallmatrix}-1&\sigma_i\\\sigma_i&0\end{smallmatrix}\right)\). Write \(\sigma_i^2=t_i(t_i+1)\), \(t_i>0\). Its negative eigenvalue is \(-1-t_i\), giving
\[
S_-(H)\ge k-1+\sum_i(\sigma_i^2+t_i)\ge k+s=|H|.
\]
Here \(\sum_i\sigma_i^2\ge s\ge2\) forces \(\sum_i t_i\ge1\). Thus with two such certified halves, even the stronger bound \(R-\lambda_2-1\ge1/(2\lambda_1)\) holds, including for asymmetric halves and inside roots.

**Empty batches do not open a loophole.** A remaining nonclique half with only one active batch, or just one satellite, has form \(K_d\vee(K_e\sqcup K_b)\), with \(d,e\ge2,\ b\ge1\). It has \(|H|-3\) twin eigenvalues \(-1\). Unless \((d,e,b)=(2,2,1)\), it contains the graph for \((3,2,1),(2,3,1)\), or \((2,2,2)\). The determinants of their three-cell quotients shifted by \(+\sqrt3 I\) are respectively \(6-4\sqrt3,\ 5-3\sqrt3,\ (1+\sqrt3)(2\sqrt3-4)\), all negative. Thus \(\lambda_{\min}<-\sqrt3\) and \(S_-(H)>|H|\). For the five-vertex exception \(E\), the determinant shifted by \(+5I/3\) is \(-4/27\), so \(S_-(E)>5-2/9\). This handles even two exceptional halves.

If \(E\) faces an intact clique, their certificates give \(S_->n-11/9\). For odd \(n\) the sign-support bound suffices. For even \(n\ge10\), projecting off the clique constant gives \(\lambda_2<15/4\): the two diagonal blocks have upper bounds \(-1\) and \(\rho(E)\le\sqrt{12}<7/2\) by Hong, and the matching block has norm at most one. Hence \(2\lambda_2+1<17/2<n-11/9\). Finally, for two intact cliques of orders \(k,l\ge4\), a single bridge has centered cross-block singular value \(\sigma=\sqrt{(1-1/k)(1-1/l)}\), giving \(S_-\ge n-2+2\sigma^2>n-1\). With at least two matched edges, matched endpoint differences give \(\sigma=1\) instead.

**Trend.** In the explicit test, increase only the full-neighborhood class, keeping one vertex per batch and bridging at a full vertex. Each order-\(k\) half lacks exactly six clique edges. The two half-constant vectors give \(\lambda_2\ge k-1-13/k\), while \(R\le k\). Thus this genuinely switched family has
\[
\frac1{2k}\le R-\lambda_2-1\le\frac{13}{k}.
\]
It approaches equality from above. This excludes the proposed mechanism, not counterexamples to the conjecture in other families.
