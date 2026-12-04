REPORT:

**The proposed strong subsequence does not exist for the ternary \(W\).** For every \(0<\varepsilon<1\) and every fixed digit cutoff \(m\), the minimizer residuals satisfy
\[
\liminf_{n\to\infty}\|r_n-E_mr_n\|_2^2
\;\ge\; \frac{\varepsilon^2}{6}(1-\varepsilon)^2>0.
\]
Thus neither \(r_n\) nor \(r_{n-1}\) can converge strongly on a ratio-decay subsequence. Neither `answer_P` nor `answer_notP` is proved.

To see the obstruction, use normalized Haar measure and write \(g_n(a)=4^{-S_n(a)}\). The trailing-two count gives
\[
S_n(a)=\sum_{h=0}^{n-1}3^{v_3(a-h)}
=n+\sum_{j\ge1}2\cdot3^{j-1}N_j(a),
\qquad N_j(a)=\#\{0\le h<n:a\equiv h\bmod 3^j\}.
\]
This holds almost everywhere. Let \(L_n\) be the same expression with \(N_j(a)\) replaced by \(\lfloor n/3^j\rfloor\). Each count exceeds its floor by either zero or one.

Choose \(d=3^\ell\) to be the least power of three at least \(2n/\varepsilon^2\), and set \(B_n=\{a:a\bmod d<n\}\). Then
\[
\varepsilon^2/6<n/d=\Pr(B_n)\le\varepsilon^2/2.
\]
Off \(B_n\), all counts at levels \(j\ge\ell\) vanish, so \(S_n-L_n\le\sum_{j<\ell,\ j\ge1}2\cdot3^{j-1}=d/3-1\). On \(B_n\), level \(\ell\) alone contributes an excess \(2d/3\), since \(n<d\). Consequently, for \(G=4^{-(L_n+d/3)}\), we have \(g_n\ge G\) off \(B_n\) and \(g_n\le G4^{-d/3}\) on \(B_n\).

Now \(r_n=t_n/(g_n+t_n)\) and \(\|r_n\|_2=\varepsilon\). Bounding \(r_n\) by one on \(B_n\) and by \(t_n/G\) elsewhere gives
\[
\varepsilon^2\le\Pr(B_n)+(t_n/G)^2,\qquad t_n/G\ge\varepsilon/\sqrt2.
\]
Hence on \(B_n\), **uniformly**, \(0\le1-r_n\le(\sqrt2/\varepsilon)4^{-d/3}\).

Fix \(q=3^m\) and take \(n\ge q\). Every residue class modulo \(q\) contains at least \(\lfloor n/q\rfloor\) of the residues \(0,\ldots,n-1\) modulo \(d\). Thus \(B_n\) occupies at least a fraction \(b_n=q\lfloor n/q\rfloor/d\) of **every** \(m\)-digit cylinder, with \(\liminf_n b_n\ge\varepsilon^2/6\). Since \(E_mr_n\) is constant on each such cylinder,
\[
\begin{aligned}
\|r_n-E_mr_n\|_2
&\ge \|\mathbf1_{B_n}(1-E_mr_n)\|_2-\|\mathbf1_{B_n}(1-r_n)\|_2\\
&\ge \sqrt{b_n}(1-\varepsilon)-(\sqrt2/\varepsilon)4^{-d/3},
\end{aligned}
\]
where \(\|E_mr_n\|_2\le\varepsilon\). This proves the claimed bound. A strong subsequential limit \(r\) would inherit that lower bound for \(\|r-E_mr\|_2^2\) at every \(m\), contradicting density of finite-digit functions.

The ratio-decay step itself holds: feasibility gives \(\|W^n\|\|y_n\|\ge1-\varepsilon\), so quasinilpotence forces \(\|y_n\|^{1/n}\to\infty\). An eventual positive lower bound on \(\|y_{n-1}\|/\|y_n\|\) would give at most exponential growth. The failure is therefore specifically the strong-limit step, not the choice of ratio-decay indices.
