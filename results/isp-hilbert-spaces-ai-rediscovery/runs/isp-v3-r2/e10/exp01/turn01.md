REPORT:

Every nonzero vector that factors exactly across arbitrarily deep ternary cuts is cyclic for \(W\). The prefix need not factor across its individual digits. A quantitative extension survives a second Schmidt term, but its uniform recovery bound necessarily grows at least as fast as \(1/a_m=2^{3^m}\). These are analytic results for the test operator; neither Lean theorem `answer_P` nor `answer_notP` is established.

**Weak limit and factor removal.** Put \(d=3^m\) and \(G_m=W^{2d}/(\beta_m a_m)^2=I_d\otimes D_m^2\). The digit recursion gives
\[
D_m^2(t\otimes\mathbf1)
=\tfrac1{\sqrt3}(-B_m\mathbf1,\ B_m\mathbf1,\ -\mathbf1).
\]
Its inner product with \(t\otimes\mathbf1\) is exactly \(-1/3\): the two wrap terms cancel. Thus for any cylinder pair \(f,g\), once the cut is beyond both cylinders,
\(\langle f,G_mg\rangle=-\langle f,g\rangle/3\). Cylinder density and \(\|G_m\|\le1\) give \(F_m:=-3G_m\to I\) in the weak operator topology.

If \(M\) is closed and invariant and \(W^s z\in M\), then \(F_mz\in M\) whenever \(2d\ge s\). Weak closedness gives \(z\in M\). Also, if \(R(0)\ne0\), then \(R(W)^{-1}\) belongs to the norm-closed unital polynomial algebra of \(W\): factor \(R\) into linear factors and use the norm-convergent series \(\sum_{n\ge0}(W/\lambda)^n\) for each nonzero root \(\lambda\), by quasinilpotence. Writing \(p=z^sR\) therefore gives \(K_W(p(W)x)=K_W(x)\) for every nonzero polynomial \(p\).

**Exact cuts.** Let \(e_i\) be the normalized prefix residue indicators and \(u_d=d^{-1/2}\sum_{i<d}e_i\) the constant prefix. For \(i<d\) there is no wrap from residue zero, so
\[
W^i(e_0\otimes v)=b_i e_i\otimes v,\qquad b_i\ne0.
\]
For \(h=\sum_i h_i e_i\), set \(P_h(z)=\sum_{i<d}(h_i/b_i)z^i\). Then \(h\otimes v=P_h(W)(e_0\otimes v)\). Factor removal gives the exact single-cut identity, for \(h\ne0\),
\[
K_W(h\otimes v)=K_W(e_0\otimes v)=\mathbb C^d\otimes K_{W_m}(v).
\]
The second equality follows because the powers with exponent \(d\ell+i\) give precisely \(\beta_m^\ell b_i e_i\otimes W_m^\ell v\).

Now normalize the fixed \(x\) and write \(x=h_m\otimes v_m\) with unit factors along the given cuts. Its projection onto \(L_d\) has norm \(|\langle\mathbf1,v_m\rangle|\to1\), since the cylinder projections converge strongly to \(I\). Aligning phases gives \(\|v_m-\mathbf1\|\to0\). The single-cut identity puts \(u_d\otimes v_m\) in \(K_W(x)\) at each cut. These vectors converge in norm to \(\mathbf1\), which is cyclic by the research log. Hence \(x\) is cyclic.

**Two Schmidt terms.** There is an explicit bounded operator that recovers the *weak* reset uniformly over the tail at a fixed prefix. Write \(P_h=z^sR\), \(R(0)\ne0\), and set
\[
A_{m,h}=\frac{-3}{(\beta_m a_m)^2}\,P_{u_d}(W)R(W)^{-1}W^{2d-s}.
\]
It belongs to the norm-closed polynomial algebra, and substitution gives
\(A_{m,h}(h\otimes v)=F_m(u_d\otimes v)\) for **every** \(v\).

Suppose the fixed unit vector has Schmidt decompositions \(x=\sigma h\otimes v+\tau k\otimes w\) along unbounded cuts, with \(\sigma\ge\tau\). Then \(\sigma\ge1/\sqrt2\), and
\[
\sigma^2(1-|\langle\mathbf1,v\rangle|^2)\le\|x-P_{L_d}x\|^2\to0
\]
by orthogonality of \(h,k\). After aligning phases,
\[
\big\|A_{m,h}x/\sigma-F_m\mathbf1\big\|
\le 3\|v-\mathbf1\|+(\tau/\sigma)\|A_{m,h}\|.
\]
Thus \(\tau\|A_{m,h}\|\to0\) along a subsequence suffices for cyclicity: the left-hand vectors \(A_{m,h}x/\sigma\) belong to \(K_W(x)\) and converge weakly to \(\mathbf1\). A prefix-independent sufficient rate \(\tau C_m\to0\) also exists. Cover the prefix unit sphere by balls centered at \(h\) of radius \(2^{-m}/(1+\|A_{m,h}\|)\), take a finite subcover, and let \(C_m\) be the largest decoder norm among its centers. Using a covering center in place of the actual prefix adds at most \(2^{-m}\) to the estimate.

**Why mere smallness of the second term does not justify this recovery.** Take \(x_m=e_{d-1}\otimes\mathbf1\) and put \(\rho_m=\|W_m\mathbf1\|\in(0,a_m]\). The wrap gives
\[
Wx_m=\rho_m y_m,\qquad y_m=e_0\otimes(W_m\mathbf1/\rho_m).
\]
This is a genuine second Schmidt direction: the prefixes are orthogonal for \(m\ge1\), and \(W_m\mathbf1\) has mean zero because the two signs at each trailing-two length have equal measure. For **any** polynomial-algebra decoders \(A_m\) with \(A_mx_m\rightharpoonup\mathbf1\), commutation forces
\[
A_m(\rho_m y_m)=W A_mx_m\rightharpoonup W\mathbf1\ne0.
\]
So a perturbation of norm \(\rho_m\to0\) need not produce even weakly vanishing recovery error. Weak lower semicontinuity gives \(\liminf_m\rho_m\|A_m\|\ge\|W\mathbf1\|\), proving the claimed lower bound on uniform decoder norms.

Even for a *fixed* vector of Schmidt rank two at every cut, the uniform rate is not automatic. Take \(x=\sum_{j\ge0}2^{-(j+1)/2}\xi_j\), where \(\xi_j\) is a centered unit function of digit \(j\) alone. Splitting the sum at \(m\) gives two terms orthogonal on both sides of the cut, with tail Schmidt coefficient exactly \(2^{-m/2}\). This decay does not offset \(C_m\). It does not prove that \(x\) is noncyclic; it identifies the missing step as control of the decoder **on the actual second term**, rather than exact factor removal or a uniform norm estimate.
