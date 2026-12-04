REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an obstruction for the ternary \(W\): **at actual Krylov sizes \(d=3^m\), no fixed polynomial filter and no choice of Riesz cuts can give summable filtered-vector changes, a positive nonzero-vector pin, and a positive properness distance along the same infinite subsequence.** The obstruction concerns strong convergence of the filtered vectors; it does not assume bounded Riesz projections. It is an exact mathematical argument, not a compiled Lean declaration.

**Resolvent identity and finite measurements.** Let \(e_0=1\), let \(P_n\) project orthogonally onto \(\mathcal K_n=\operatorname{span}\{W^j1:0\le j<n\}\), and put \(T_n=P_nW|_{\mathcal K_n}\), \(\chi_n(z)=\det(zI-T_n)\). In the orthonormal Arnoldi basis set \(h_j=\langle e_j,We_{j-1}\rangle>0\) for \(j\ge1\), and \(\kappa_n=\prod_{j=1}^n h_j\). For \(r_n=(zI-T_n)^{-1}e_0\), Cramer's rule gives its last coordinate as \(\kappa_{n-1}/\chi_n(z)\): the relevant minor is triangular with the first \(n-1\) subdiagonal entries, with the signs canceled by the cofactor sign. Thus for \(m>n\),
\[
(zI-T_m)r_n=e_0-\frac{\kappa_n}{\chi_n(z)}e_n.
\]
Consequently, on a common selecting contour \(\Gamma\), the filtered vectors \(v_n=f(T_n)R_ne_0\) satisfy
\[
v_m-v_n=\frac{\kappa_n}{2\pi i}\int_\Gamma
 \frac{f(z)}{\chi_n(z)}(zI-T_m)^{-1}e_n\,dz .
\]
In particular the numerator includes \(h_n\), the subdiagonal **leaving** the smaller section.

For the positively oriented boundary of the right half unit disk, the numerical results were:

| \(n\) | \(\operatorname{rank}R_n\) | \(\operatorname{dist}(1,\operatorname{ran}R_n)\) | \(\lvert\langle1,v_n\rangle\rvert,\ f=1\) | same, \(f=z\) | change from preceding size, \(f=1\) | same, \(f=z\) |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 0.930987 | 1.28204 | 0.151859 | — | — |
| 9 | 5 | 0.561539 | 264.328 | 16.6430 | 678.849 | 50.5233 |
| 27 | 13 | 0.722652 | \(4.72867\cdot10^{10}\) | \(1.81296\cdot10^8\) | \(2.43593\cdot10^{11}\) | \(1.02744\cdot10^9\) |

These are approximations, not interval certificates. The sections used the Gram matrices of the actual vectors \(W^j1\). The filtered vectors were obtained by summing selected resolvent residues in a common Hilbert-space coordinate system; orthonormalizing the selected residue vectors gave the distances. The following obstruction does not rely on these numbers.

**1. The Krylov coefficient bound.** Write \(b_j=\prod_{k<j}w(k)\), \(U_j=W^j1/b_j\), and \(d=3^m\). These signed \(b_j\) are not the Arnoldi products \(\kappa_j\). At \(a=dq+r\), \(0\le r<d\), the product defining \(U_j(a)\), \(j<d\), has two cases:
\[
r\ge j:\quad U_j(a)=\frac{b_r}{b_jb_{r-j}};
\qquad
r<j:\quad |U_j(a)|\le \epsilon_d:=2^{-2d/3}.
\]
In the second case the conditional mean given \(r\) is zero: exactly one factor is the boundary weight \(w(dq-1)\), which has mean zero, and all other factors are fixed. For the bound, every block of length \(j\) contains at least \(\lfloor j/3^i\rfloor\) sites ending in \(i\) twos. The crossing block contains an extra such site at \(i=m\), contributing \(2\cdot3^{m-1}\) beyond the exponent \(E(j)=-\log_2|b_j|\). The same counting without the extra site gives \(|U_j|\le1\) everywhere.

Let \(Vt=\sum_{j<d}t_jU_j\). Its conditional mean on residues has value vector \(Lt\), where \(L_{rj}=b_r/(b_jb_{r-j})\) for \(r\ge j\), zero otherwise. The key is that \(\|L^{-1}\|\) grows only polynomially in \(d\). Indeed, let \(D\) be the length-\(d\) truncated forward shift with weights \(w(0),\ldots,w(d-2)\). Then
\[
 L=\sum_{j<d}D^j/b_j
   =\prod_{s=1,3,\ldots,d/3}(I+B_s-B_s^2),\qquad B_s=D^s/b_s .
\]
The factorization follows by ternary digit expansion: \(b_{ks+r}=b_{ks}b_r\) for \(r<s\), and \(b_{2s}=-b_s^2\). Block counting gives \(\|B_s\|\le1\) and \(\|B_s^9\|\le |b_{9s}|/|b_s|^9=2^{-12s}\). The inverse series of \(1+t-t^2\) has coefficients of modulus at most \(2^k\) in degree \(k\). Grouping its evaluation at \(B_s\) in blocks of nine bounds the inverse factor norm by \(\sum_{k=0}^8 2^k/(1-2^9 2^{-12})=584\). Hence
\[
 \|t\|_2\le\sqrt d\,584^m\|Vt\|,
\]
by contraction of conditional expectation. Here \(584^m\) is polynomial in \(d\).

**2. All Ritz values lie strictly inside the coefficient-control disk.** The vector \(U_d\) is a constant multiple of the boundary weight on every residue, so has conditional mean zero and norm at most one. From the crossing bound, \(|\langle U_j,U_d\rangle|\le\epsilon_d\) for \(j<d\). Write \(P_dU_d=Va\). The normal equations and step 1 give
\[
 \|a\|_2\le d^{3/2}584^{2m}\epsilon_d,\qquad
 \chi_d(z)=z^d-\sum_{j<d}a_j(b_d/b_j)z^j .
\]
The polynomial formula follows because its evaluation at \(T_d\) annihilates the cyclic seed. Put \(\rho_d=|b_d|^{1/d}=2^{-1-2m/3}\). The floor formula for \(E(j)\) gives \(|b_j|\ge\rho_d^j\) for \(j\le d\). On \(|z|=3\rho_d/4\) the perturbing sum is therefore at most \(4|b_d|\|a\|_2\), whereas \(|z|^d=|b_d|(3/4)^d\). Since \(2^{-2/3}<3/4\), Rouché's theorem places **every** Ritz value inside this circle for sufficiently large \(d\).

**3. The smaller side of any cut cannot have a nonzero strong filtered limit.** Take whichever of \(R_d,I-R_d\) has rank at most \(d/2\), calling it \(S_d\). Write \(x_d=f(T_d)S_d1=q_d(W)1\) with \(\deg q_d<d\), using the Krylov basis. Cyclicity gives the operator equality \(q_d(T_d)=f(T_d)S_d\), since both sides commute with \(T_d\) and agree on \(1\). Thus \(q_d\) vanishes at the complementary Ritz values with their algebraic multiplicities: a cyclic matrix has one Jordan block per eigenvalue. This supplies at least \(d/2\) zeros unless \(q_d\) is identically zero, which already gives \(x_d=0\).

Suppose \(\|x_d\|\) stays bounded. Write \(t_j=b_j[z^j]q_d\). Step 1 bounds \(\sum|t_j|\) polynomially in \(d\), so \(G_d(w)=q_d(\rho_dw)\) is polynomially bounded on the unit disk. Divide out the Blaschke factors for its \(d/2\) or more zeros in \(|w|\le3/4\). The quotient retains the boundary bound, and each factor has modulus at most \((1/2+3/4)/(1+3/8)=10/11\) on \(|w|\le1/2\). Cauchy's estimate now gives
\[
 |t_j|\le \operatorname{poly}(d)(10/11)^{d/2}|b_j|(2/\rho_d)^j.
\]
For \(1\le j\le d/243\), the last factor is at most \(2^{6d/243}\). Indeed, taking \(\ell=\lfloor\log_3 j\rfloor\) in the floor sum gives \(E(j)\ge j+(2/3)j\ell-3^\ell\); hence the base-two logarithm of the factor is at most \(j(8/3+(2/3)\log_3(d/j))\), increasing up to the stated bound. Since \(2^{6/243}\sqrt{10/11}<1\), all these low coefficients, including \(t_0\) by the same Cauchy estimate, are exponentially small.

On the event \(A_m=\{r<d/243\}\), all higher columns cross the boundary. Their total contribution is at most \(\epsilon_d\sum |t_j|\); the low columns contribute exponentially little since \(|U_j|\le1\). Thus \(\|1_{A_m}x_d\|\to0\). But \(A_m\) specifies five zero ternary digits at positions moving to infinity. For every fixed \(x\in H\),
\[
 \|1_{A_m}x\|^2\longrightarrow \|x\|^2/243:
\]
this is eventual independence for functions of finitely many low digits, followed by \(L^1\) approximation of \(|x|^2\). It follows that **any strong limit of these smaller-side vectors is zero**.

Finally suppose \(v_d=f(T_d)R_d1\) converges along a subsequence. The complementary vector is \(f(W)1-v_d\) once \(d>\deg f\). Passing to a further subsequence on which the same side is smaller shows that the limit is either \(0\) or \(f(W)1\). The former loses the nonzero pin. In the latter case, for nonzero \(f\), \(f(W)1\) is cyclic: write \(f(z)=z^kg(z)\) with \(g(0)\ne0\); \(g(W)\) is invertible by quasinilpotence, \(W^k\) has dense range, and \(1\) is cyclic. Since \(P_dWP_d\to W\) strongly and the compressions are uniformly bounded, \(p(T_d)v_d\to p(W)f(W)1\) for every polynomial \(p\). The left side lies in \(\operatorname{ran}R_d\), so cyclicity forces \(\operatorname{dist}(1,\operatorname{ran}R_d)\to0\).

Summable changes imply strong convergence, so the proposed progress signal is ruled out at the ternary-power Krylov sizes. The argument does not rule out other Krylov sizes or settle whether \(W\) has a nontrivial invariant subspace.
