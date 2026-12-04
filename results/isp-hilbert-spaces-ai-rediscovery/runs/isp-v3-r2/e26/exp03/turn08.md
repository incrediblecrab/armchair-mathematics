REPORT:

Neither `answer_P` nor `answer_notP` is proved. **Maximizing the two pins forces exponential norm growth:** if \(N_d\) is the minimum commutator-solution norm at the largest attainable common pin, then
\[
\lim_{d=3^m\to\infty}\frac{\log_2 N_d}{d}=\frac13.
\]
At a smaller fixed common pin of \(1/3\), the minimum is exactly \(1\) at all three requested sizes. Those particular witnesses lose their pins at larger depths.

| Cylinder size \(d\) | Largest common pin squared | Minimum norm \(N_d\) at that pin |
|---:|---:|---:|
| 3 | \(1\) | \(1\) |
| 9 | \(2/3\) | \(\sqrt{\lambda_{\max}}/2=1.1234898018\ldots\), where \(\lambda_{\max}\) is the largest root of \(\lambda^3-6\lambda^2+5\lambda-1\) |
| 27 | \(5/9\) | \(28.660323<N_{27}<28.660381\), certified by rational inequalities |

**Finite minimization.** In normalized cylinder coordinates, \(W_de_j=w(j)e_{j+1}\) for \(j<d-1\), and \(W_de_{d-1}=0\): the weight on the last cylinder has Haar mean zero. Write \(d=3h\), and pin \(u,v\) against the normalized residue-\(1,0\) indicators respectively. If \([W_d,B]=uv^*\), then \(v^*W_d^ku=0\) for every \(k\), by cyclicity of finite-dimensional trace. Thus \(\max\operatorname{supp}v<\min\operatorname{supp}u\): otherwise taking \(k\) equal to the difference of these two endpoints gives exactly one nonzero summand.

Across such a cut, at most \(h+1\) sites in total can contribute to the two pins. A residue pair \(3i,3i+1\) can contribute both sites only if the cut splits that pair. By Cauchy–Schwarz, the largest common pin is therefore \(\sqrt{L/h}\), where \(L=(h+1)/2\). Equality fixes both unit legs up to phase: \(u\) is flat on the last \(L\) residue-\(1\) sites and \(v\) on the first \(L\) residue-\(0\) sites.

For those legs, the only nonzero residue block of \(uv^*\) is \(D_{ij}=L^{-1}\mathbf1_{i\ge L-1}\mathbf1_{j\le L-1}\). Averaging \(B\) over the order-three grading preserves the equation and cannot increase its norm, since \(W_d\) and \(uv^*\) have the same grade. The three diagonal blocks of the averaged solution must be \(C+2D,C,C\), with
\[
AC=(C+2D)A,\qquad A e_j=w(3j+2)e_{j+1},\qquad A e_{h-1}=0.
\]
An exact solution starts with \(C_0=0\) and sets \(C_{j+1}=AC_j/w(3j+2)-2D_{j+1}\), using column subscripts. It is lower triangular, so the final boundary equation \(AC_{h-1}=0\) also holds. All other solutions differ by a polynomial in \(A\), because \(e_0\) is cyclic for \(A\). Real coefficients suffice by conjugation averaging.

At \(d=3\), \(B=\operatorname{diag}(1,-1,-1)\) gives \(e_1e_0^*\), and \(1\le 2\|W_d\|\|B\|=\|B\|\) proves optimality. In fact \(-I+2e_0e_0^*\) gives the same commutator at every depth, with common pin \(1/\sqrt h\). This proves the \(1/3\)-pin result for \(d=3,9,27\), but not for unbounded \(d\).

For maximal pins, let \(J\) reverse the \(h\) coordinates. Averaging with \(C\mapsto-J(C+2D)^tJ\) preserves feasibility and gives \(C+2D=-JC^tJ\), so the objective becomes just \(\|C\|\). At \(d=9\) the resulting family is
\[
C(t)=\begin{pmatrix}1/2&0&0\\t&-1/2&0\\-1/2&-t-1&-1/2\end{pmatrix}.
\]
The characteristic polynomial of \(4C(t)^tC(t)\) is
\(\lambda^3-(6+2q)\lambda^2+(5+2q+q^2)\lambda-1\), \(q=(2t+1)^2\). Thus the norm is symmetric about \(t=-1/2\); convexity makes that midpoint optimal. At \(d=27\), reversal leaves just four free real coefficients, on \(A,A^3,A^5,A^7\). The turn-6 calculation certified the upper endpoint by positive leading principal minors of \(28.660381^2 I-C^tC\). For the lower endpoint it constructed a rational trace-dual matrix annihilating all four free directions, with pairing divided by its certified nuclear-norm budget greater than \(28.660323\). Floating-point optimization located the witnesses but was not used to certify either inequality.

**Why maximal pins fail asymptotically.** Split \(d=3h\) into three consecutive blocks of length \(h\). The internal shifts are all \(W_h\); the only connecting bonds are \(+2^{-h}\) and \(-2^{-h}\). For a contraction \(V=p(W_h)\), let \(X=|0\rangle\langle2|\otimes V\). The two connecting bonds give \(\|[X,W_d]\|_1\le 2^{1-h}\). Consequently
\[
|v^*Xu|=|\operatorname{tr}([X,W_d]B)|\le 2^{1-h}\|B\|.
\]
For \(h\ge9\), take \(V=W_h^5/b_5\), where \(b_5=\prod_{j<5}w(j)=1/128\). Every five-bond interval contains a carry, so \(V\) is contractive. On the residue-\(1\) starts contributing to \(v^*Xu\), the unnormalized products are \(w(3t+2)w(3t+5)/8\). The \(t\equiv0\bmod3\) terms each equal \(-1/512\); the remaining terms cancel in adjacent pairs, including the correct truncation at the end. There are \(h/9\) terms of the first kind. Dividing by \(Lb_5\) gives \(|v^*Xu|=h/(36L)\), hence
\[
N_{3h}\ \ge\ \frac{2^h h}{36(h+1)}.
\]

For the matching exponential upper rate, the negative base-two log of an internal \(A\)-bond is \(3+\sum_{r\ge1}2\cdot3^r\mathbf1_{3^r\mid j+1}\). Two equal-length internal intervals differ in each divisibility count by at most one, so their product moduli differ by a factor at most \(2^{h-3}\). Unrolling the column recursion, each term is an \(A\)-power applied to a column of \(2D\), divided by a bond product of the same length. The sum of the column norms of \(D\) is at most \(\sqrt h\), since \(D\) is a unit-leg outer product. Thus each solution column of \(C\) has norm at most \(2\sqrt h\,2^{h-3}\), and \(N_{3h}\le 2h\,2^{h-3}+2\). Together the bounds give the stated limit.

**Two obstructions beyond maximal pins.**

1. Any uniformly bounded sequence of solutions has limiting common pin at most \(\sqrt{18350/39321}=0.68313377\ldots\). To see this, write \(d=mh\) with both powers of three tending to infinity. Discard the \(h\)-block containing the first nonzero coordinate of \(u\); this loses at most \(1/\sqrt m\) from either pin. Compress \(u,v\) against the flat block-index vectors on the complete suffix and prefix, giving \(U,V\) of norm at most one. If these block fractions are \(q,p\), the real sum of the compressed pins, after phase choices, is at least \((\delta-1/\sqrt m)(1/\sqrt p+1/\sqrt q)\ge2\sqrt2(\delta-1/\sqrt m)\) for common pin \(\delta>1/\sqrt m\). The same corner trace test works between these flat block-index vectors: the connecting shift has norm \(2^{-h}\). With \(K=-W_h^5/b_5\), it gives \(|V^*KU|\le2^{1-h}\|B\|\). Thus for \(z=(U,V)\) and \(G=\left(\begin{smallmatrix}I&K^*\\K&I\end{smallmatrix}\right)\ge0\), one has \(z^*Gz\le2+2^{2-h}\|B\|\). Let \(b\) be the pair of normalized residue indicators. Solving \(Gy=b\) on the matched coordinate pairs gives \(y^*Gy=2(1-g)\), with \(g=(3/h)\sum a/(1+a)\) over the residue-\(1\) starts, where \(a\) is the signed entry of \(K\). There are \(h/9\) entries \(1/4\); the others occur in pairs \(\pm x\), \(|x|\le1/256\), each pair contributing at least \(-2/65535\) to the sum. Unmatched pin coordinates have identity diagonal. Hence \(g\ge(1/5-2/65535)/3\). Applying \(|b^*z|^2\le(y^*Gy)(z^*Gz)\) and passing to the limit gives the claimed ceiling.
2. Even changing complex profiles fail if they are periodic on a substantial block of each leg. For \(d=3h\), suppose block components of norms \(a,b>0\) are normalized repetitions of profiles of length \(\ell=3^s\le h/3\). Then
\[
\|B\|\ge \frac{ab\,2^{h-1-4(\ell-1)}}{3\sqrt{2\ell-1}}.
\]
Indeed, put \(b_i=\prod_{j<i}w(j)\), \(\rho=|b_{\ell-1}2^{-\ell}|^{1/\ell}=2^{-1-2s/3}\), and \(z_i=b_i/\rho^i\). Counting divisible sites in the prefix gives \(1\le|z_i|\le2^{\ell-1}\) for \(i<\ell\). Each scaled power \((W_h/\rho)^k\), \(k<2\ell\), is a partial shift with entries bounded by \(2^{\ell-1}\): its entries are a low-coordinate ratio \(z_q/z_p\) times normalized carry weights of modulus at most one. On repeated profiles the first two flat carry moments are \(0,-1/3\), respectively. Single carry weights cancel by sign at each level; consecutive products give one \(-1\) per triple and the other terms cancel in pairs, with zero final wrap. For unit profiles \(u',v'\), put \(x_p=u'_p/z_p\), \(y_q=\overline{v'_q}z_q\). The scaled power at \(k=r\ge0\) extracts \(S_r=\sum_p x_p y_{p+r}\); at \(k=2\ell+r\) for \(r<0\) it extracts \(-S_r/3\). These \(S_r\) are the coefficients of the product of the reversed-\(x\) polynomial and the \(y\) polynomial. For a polynomial \(P\), factoring gives \(\|\operatorname{coeff}P\|_2\le2^{\deg P}M(P)\) for Mahler measure \(M\), while Jensen and Parseval give \(M(P)\le\|\operatorname{coeff}P\|_2\). Multiplicativity and the bounds on \(z_i\) therefore give \(\max_r|S_r|\ge2^{-3(\ell-1)}/\sqrt{2\ell-1}\). Dividing the selected power by \(2^{\ell-1}\) gives a contraction; the corner trace test proves the bound. In particular \(\ell=o(d)\) and \(ab\) bounded below already force exponential growth.

**What remains.** A bounded, positively pinned sequence would genuinely yield an invariant subspace for this \(W\). Extending the sections by zero and taking weak subsequences gives \([W,B]=uv^*\) with both limit legs nonzero: the compressed shifts and their adjoints converge strongly, and rank-one matrix coefficients factor. In fact no determinant argument is needed here. The cylinder projection \(P_h\) satisfies \(\|[P_h,W]\|_1\le2^{1-h}\): in block coordinates only the carry term fails to commute, and its block-index shift of norm \(2^{-h}\) is commuted with a rank-one flat projection. Testing against the finite-rank \(W^kP_h\) gives \(|v^*W^kP_hu|\le2^{1-h}\|W^k\|\|B\|\). Letting \(h\to\infty\) puts the closed orbit span of \(u\) inside \(v^\perp\).

The maximal-pin strategy is therefore dead, but the estimates do not rule out smaller fixed positive pins with nonperiodic legs. I found neither such a uniformly bounded family nor an obstruction covering it. No Lean declaration for either answer was obtained.
