REPORT:

**No counterexample: both exchanges work.** The exact objective gains show that every minimizer under the degree cap \(\Delta\), rooted at a median of its Perron weights, has every level before the last full. The supplied last-level pruning theorem then proves the stated minimum for every feasible \((n,\Delta)\), without asserting uniqueness.

Write \(\Phi_X(u)=2\tau_X^\top u-u^\top(L_X+sI)u\) and \(Q_X(s)=\max_u\Phi_X(u)\). For a tree \(T\), normalize its Perron vector by \(\mathbf1^\top f=1\), and set \(y=D_Tf\), \(s=2/\rho(T)\). The identities \(L_TD_T=\tau_T\mathbf1^\top-2I\) and \(D_T\tau_T=(n-1)\mathbf1\) give
\[
(L_T+sI)y=\tau_T,\qquad Q_T(s)=\Phi_T(y)=n-1.
\]
Thus \(y\) is the unique maximizer. Since \(Q_X'(s)=-\|(L_X+sI)^{-1}\tau_X\|^2<0\), any trial value above \(n-1\) certifies \(\rho(X)<\rho(T)\).

**Subtree swap.** Let \(T\) minimize the radius under the cap. Across a parent–child edge \(pc\), with child subtree \(S_c\), the distance definition gives \(y_c-y_p=1-2f(S_c)\). Rooting at a weighted median makes this nonnegative on every outward edge. To extend the ordering across branches, suppose levels \(k-1,k\) are ordered, but \(y_a>y_b\) for vertices at depths \(k,k+1\). Their parents \(p,q\) satisfy \(y_p\le y_q\). The subtrees at \(a,b\) are disjoint: overlap would require \(a=q\), contradicting outward monotonicity. Swapping their attachments preserves degrees and gives the exact gain
\[
\Phi_X(y)-\Phi_T(y)=2(y_q-y_p)(y_a-y_b).
\]
If \(y_q>y_p\), this is positive. If \(y_q=y_p\), the derivative at coordinate \(p\) changes from zero to \(2(y_b-y_a)\); optimizing just that coordinate gains a further \((y_a-y_b)^2/(\deg_X(p)+s)>0\). Both contradict minimality. Starting with the root and level one proves the ordering at all depths.

**Child transfer.** Let \(p\) be shallower than \(q\) with spare degree, and move a child subtree \(S\) of \(q\) to \(p\). Put \(m=|S|\), \(w=f(S)>0\), and \(d=y_q-y_p\ge0\). Expanding the changed edge and degree terms gives
\[
\Phi_X(y-t\mathbf1_S)-\Phi_T(y)
=4dw-d^2+2dt-(1+sm)t^2.
\]
At \(t=d/(1+sm)\), the gain is exactly
\[
4dw-\frac{sm\,d^2}{1+sm}
=sm\,d\left(2\operatorname{mean}_S(y)-\frac d{1+sm}\right).
\]
For \(d>0\) this is positive because \(\operatorname{mean}_S(y)\ge y_q\ge d\). For \(d=0\), the derivative at \(p\) changes from zero to \(-4w\), so optimizing that coordinate gains \(4w^2/(\deg_X(p)+s)>0\).

Taking \(q\) to be a deepest parent now forces every shallower vertex to be saturated. Consequently \(T\) is obtained from the full tree of the same height by deleting only last-level leaves. The pruning theorem says that packing those deletions consecutively cannot increase the radius. The resulting complete tree therefore attains the minimum under the cap and, since its maximum degree is exactly \(\Delta\), in the requested class as well.

**Concrete check of the zero-gain tie.** Take \(T\) with edges \(01,02,13,24,25,36,37\), and replace \(13\) by \(03\) to obtain \(X\). Both have maximum degree three. Symmetry gives \(y_0=y_1\), so the unoptimized transfer gain is exactly zero. Nevertheless, for \(x=D_X\mathbf1=(11,17,13,13,19,19,19,19)^\top\), the distance matrices certify
\[
\rho(X)\le\max_i\frac{(D_Xx)_i}{x_i}
=\frac{195}{11}
<\frac{37}{2}
=\frac{\mathbf1^\top D_T\mathbf1}{8}
\le\rho(T).
\]
