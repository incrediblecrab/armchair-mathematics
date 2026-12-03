REPORT:

**Every choice of signs fails for the dyadic section-root construction.** Let \(A_N\) be the \(N=2^k\) section of \(B_1\), and let \(Q_N\) project onto bit-basis coordinates \(N/2,\ldots,N-1\). For \(N\ge4\), every square root \(X_N^2=c_0A_N\) satisfies
\[
\|Q_NX_Ne_0\|\ \ge\ \sqrt{\frac{2-\sqrt2}{8}}\;\frac{2^N}{N^2}.
\]
Thus even the norm of the escaping tail on the single cyclic vector diverges.

To see this, number the tail bits starting at \(\ell=0\), corresponding to original bit \(1\). Write \(C_\ell\) for the remaining section starting at bit \(\ell\), acting identically on earlier bits. Then \(C_0=A_N\) and \(C_k=I\), since the all-zero tail compression is \(1\). From \(D^2=R^2=0\) and \(DR+RD=I\), the section recursion gives \(C_\ell^2=c_{\ell+1}C_{\ell+1}\). Since \(c_j=4^{-2^j}\), induction gives
\[
A_N^{2^\ell}=4^{-\ell2^\ell}C_\ell.
\]
When bit \(\ell\) of \(i\) is zero, \(C_\ell e_i=e_i+e_{i+2^\ell}\). Hence, writing \(i\preceq m\) for bit inclusion and \(\rho=4^{-k}=N^{-2}\), we have for \(0\le m<N\)
\[
(A_N/\rho)^m e_0=w_m\sum_{i\preceq m}e_i,\qquad
w_m=\prod_{\ell:\,\mathrm{bit}_\ell(m)=1}4^{(k-\ell)2^\ell}.
\]
These vectors are triangular with nonzero diagonal, so \(e_0\) is cyclic. Also \(A_N^N=\rho^NI\). Consequently the spectrum consists of all \(N\) simple points \(\rho\zeta^s\), where \(\zeta=e^{2\pi i/N}\).

Every \(X_N\) commutes with \(A_N\). On its \(s\)-th eigenline the root therefore acts by \(f_s/(2N)\), where \(f_s=\varepsilon_s e^{\pi i s/N}\), \(\varepsilon_s\in\{-1,1\}\), since \(c_0=1/4\). Set \(\alpha_m=N^{-1}\sum_s f_s\zeta^{-sm}\). Fourier interpolation and the bit formula give the requested coordinates:
\[
(X_Ne_0)_i=\sum_{m\succeq i}u_m,\qquad u_m=\frac{w_m\alpha_m}{2N}.
\]

The key is that a fixed amount of Fourier mass must lie in \(B=\{N/2,\ldots,N-1\}\). Parseval gives \(\sum_m|\alpha_m|^2=1\), and the real signs give \(\alpha_{1-m}=\overline{\alpha_m}\) modulo \(N\). This reflection pairs \(0\) with \(1\) and sends every index from \(2\) through \(N/2-1\) into \(B\). Thus
\[
\|\alpha_B\|_2^2\ge\tfrac12-|\alpha_0|^2.
\]
In any fixed direction, the signs maximizing the projection of \(\sum_s\varepsilon_s e^{\pi i s/N}\) select \(N\) consecutive vertices of the regular \(2N\)-gon. Their geometric sum has modulus \(1/\sin(\pi/(2N))\). Hence
\[
|\alpha_0|\le\frac1{N\sin(\pi/(2N))}\le\frac1{4\sin(\pi/8)},
\]
where the denominator increases under doubling. This gives \(\|\alpha_B\|_2^2\ge(2-\sqrt2)/8\).

Finally, put \(x=X_Ne_0\). Boolean inversion gives \(u_m=\sum_{i\succeq m}(-1)^{|i|-|m|}x_i\), with \(|i|\) the bit count. For \(m\in B\) all these supersets lie in \(B\), so Cauchy–Schwarz gives \(\|u_B\|_2\le (N/2)\|x_B\|_2\). But the top bit alone contributes \(4^{N/2}=2^N\) to \(w_m\) throughout \(B\). Therefore \((N/2)\|x_B\|_2\ge 2^N\|\alpha_B\|_2/(2N)\), proving the claim.

This rules out a bounded subsequence of exact section roots. An infinite-dimensional square root need not compress to exact section roots, so the estimate does not exclude other invariant graphs. Neither `answer_P` nor `answer_notP` is proved.
