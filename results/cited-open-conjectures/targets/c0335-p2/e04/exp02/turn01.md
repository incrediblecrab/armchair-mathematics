REPORT:

**No counterexample occurs in this family.** Let \(S_h\) be the radius-\(h\) cubic ball. Let \(T_k\) attach one new leaf to each of two frontier vertices at distance \(2k\), with \(T_0=C\) attaching both to the same vertex. For every \(h\ge1\), the exact ordering is
\[
\rho(C)=\rho(T_0)<\rho(T_1)<\cdots<\rho(T_h).
\]
Thus sibling parents give the closest competitor. For fixed \(k\ge1\), its generalization has gap \(\rho(T_k)-\rho(C)\sim 4k/(3\cdot2^h)\): the gap vanishes but never reverses sign.

**Explicit certificate at \(n=12\).** Take \(h=2\). Choose two children \(u,v\) of the same depth-one vertex. Attach both new leaves to \(u\) in \(C\), and one each to \(u,v\) in \(T_1\). For each tree use its all-vertex distance matrix \(D\) and the positive integer vector \(x=D^2\mathbf1\). The maximum coordinate ratio \((Dx)_i/x_i\) for \(C\) and the minimum for \(T_1\) give
\[
\rho(C)\ \le\ \frac{42473}{1271}
\ <\ \frac{67}{2}\ <\
\frac{24935}{743}\ \le\ \rho(T_1).
\]

**Exact computation for every height.** Write \(D=D(S_h)\), \(s=\rho(S_h)\), \(R=(tI-D)^{-1}\) for \(t>s\), and \(w_u=\mathbf1+De_u\). By symmetry the new leaves have equal Perron coordinates. Eliminating the old vertices therefore makes \(\rho(T_k)\) the unique root above \(s\) of
\[
t=\phi_k(t):=2+2k+q_k^\top Rq_k,\qquad q_k=(w_u+w_v)/\sqrt2.
\]
The right side is strictly decreasing. With \(f=e_u-e_v\) and \(L\) the Laplacian of \(S_h\), the exact excess is
\[
E_k(t):=\phi_k(t)-\phi_0(t)
=2k-\tfrac12(Df)^\top R(Df)
=f^\top(L+2I/t)^{-1}f.
\]
The last equality follows from \(LD=(2\mathbf1-\deg)\mathbf1^\top-2I\): on the subspace antisymmetric under the swap of \(u,v\), this gives \(LD=-2I\).

The excess also has a scalar recurrence that certifies the **strict ordering by parent distance**. Set \(a=2/t\), \(r_1=(1+a)^{-1}\), and \(r_{j+1}=(3+a-2r_j)^{-1}\). Then
\[
E_0=0,\qquad E_j-E_{j-1}=2r_j\prod_{i=1}^{j-1}r_i^2>0.
\]
Indeed, antisymmetry sets the common ancestor to zero. On either binary branch, adjoining a parent above two identical subbranches gives inverse diagonal \(r_j\) at that parent by a scalar Schur complement; the previous top-to-leaf inverse entry is \(\prod_{i<j}r_i\). In particular \(E_1(t)=2t/(t+2)\) exactly. Since the ordering holds at every \(t>s\), it orders the Perron roots themselves, not just the excesses.

**Gap trend.** Put \(m=3\cdot2^h-2\). The depth deficit of a uniform old vertex and its common-ancestor depth with a fixed frontier vertex both have geometric tails. Consequently \(D=2h\mathbf1\mathbf1^\top+O(m)\) in operator norm and \(q_k=2\sqrt2h\mathbf1+O(\sqrt m)\) in Euclidean norm. Thus \(s\sim2hm\), and the Perron pole of \(q_k^\top Rq_k\) has residue \(\sim8h^2m\). Both augmented roots are between \(s\) and \((2h+2)(m+1)\); there the non-Perron part is \(O(h)\), so the secular equation puts both roots asymptotically \(4h\) above \(s\). Between them, \((t-\phi_k(t))'\sim m/2\). The recurrence gives \(E_k(\rho(C))\to2k\) for fixed \(k\), yielding the stated gap by the mean value theorem.

This rules out the entire split-parent construction, not counterexamples among other cubic trees.
