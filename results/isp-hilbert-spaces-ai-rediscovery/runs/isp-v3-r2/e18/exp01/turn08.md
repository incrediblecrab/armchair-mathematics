REPORT: Neither `answer_P` nor `answer_notP` is proved. The proposed separation is impossible for the ternary \(W\) with \(u=1\): if the Gram energy tends to zero on **one fixed nonzero vector**, it tends to zero on **every fixed vector**. This includes non-cylinder vectors and holds for arbitrary positive scales \(t_m\) at \(n=3^m\).

**Kernel criterion.** Write \(B=I+tG_n\) and \(q(z)=\|B^{-1/2}z\|\), so \(q(z)^2=\langle B^{-1}z,z\rangle\). Since \(WBW^*\le B\), the operator \(B^{-1/2}WB^{1/2}\) is contractive. Thus \(q(Wz)\le q(z)\), and \(q(z)\le\|z\|\). For a sequence of such seminorms, \(M=\{z:q_m(z)\to0\}\) is a closed invariant subspace: closedness follows from \(|q_m(z)-q_m(v)|\le\|z-v\|\), uniformly in \(m\). The requested estimates on \(x,y\) would make \(M\) nontrivial and proper. No weak operator cluster point is needed.

**Why separation fails.** Put \(d=3^m\), \(r_l=\|W^{3^l}\|=|\beta_l|a_l\), and take \(n=d\). Fix \(s\ge1\) and put \(L=3^{m+s}\). Let \(P_{m,s}\) be the orthogonal projection onto the span of the indicators of residues \(h\bmod L\) for \(0\le h<d\). For \(d\le k<L\),
\[
P_{m,s}W^k1=0.
\]
Indeed, at output \(h+Lz\) the offsets \(h-k,\ldots,h-1\) contain exactly one offset equal to \(-1\bmod L\), namely \(-1\). All other weights are constant in \(z\); the exceptional weight \(w_{m+s}(z-1)\) has Haar mean zero. On a cylinder \(f\) of depth at most \(m\), the projection retains exactly the event that the next \(s\) digits are zero. Hence \(\|P_{m,s}f\|^2=3^{-s}\|f\|^2\), and by density \(\|P_{m,s}x\|^2\to3^{-s}\|x\|^2\) for every fixed \(x\).

The remaining columns satisfy \(\sum_{k\ge L}\|W^k1\|^2\le(4/3)r_{m+s}^2\), since \(\|W\|=1/2\). Applying Cauchy–Schwarz to \(B^{1/2}P_{m,s}x\) and \(B^{-1/2}x\) gives
\[
\|P_{m,s}x\|^2\le \bigl(1+(4/3)t_m r_{m+s}^2\bigr)q_m(x)^2.
\]
Consequently \(q_m(x)\to0\) for \(x\ne0\) forces \(t_m r_{m+s}^2\to\infty\) for **each** fixed \(s\).

For the converse estimate, set
\[
Z_l=W^{3^l}/(\beta_l a_l),\qquad C_l=I-Z_l+2Z_l^2.
\]
Then \(\|C_l\|\le4\). On a cylinder \(f\) of depth at most \(l\), \(C_l f\) differs from \(1_{\{\mathrm{digit}\ l=0\}}f\) in norm by at most \(3a_l^2\|f\|\). To see this, write the output as \(h+3^lz\). The multipliers of \(Z_l,Z_l^2\) on \(f\) are \(w_l(z-1)/a_l\) and \(w_l(z-2)w_l(z-1)/a_l^2\). Substituting \(z=0,1,2\bmod3\) gives multipliers of \(C_l\) of the forms \(1-3e,2e,0\), respectively, with \(|e|\le a_{l+1}/a_l=a_l^2\).

Put \(Q=C_{m+s-1}\cdots C_m\). After each digit restriction the resulting cylinder still has depth at most the next index. Telescoping the preceding error bound therefore gives an error at most \(3a_m^2(1+4+\cdots+4^{s-1})\|f\|\) against restriction to \(s\) zero digits. By density and \(\|Q\|\le4^s\),
\[
\|Qy\|\longrightarrow 3^{-s/2}\|y\|
\quad\text{for every fixed }y.
\]

Let \(b=\prod_{l=m}^{m+s-1}r_l^2\). The polynomial \(I-Q\) has no constant term, its powers all have exponent at least \(d\), and its coefficient absolute sum is at most \(4^s/b\). Each such column satisfies \(q_m(W^k1)\le1/\sqrt{t_m}\), by the rank-one lower bound \(B\ge t_m(W^k1)\otimes(W^k1)^*\). Thus
\[
q_m((I-Q)1)\le \frac{4^s}{b\sqrt{t_m}}.
\]
Since \(L=d+\sum_{l=m}^{m+s-1}2\cdot3^l\), submultiplicativity gives \(r_{m+s}\le r_m b\le b\). The necessary scale condition makes the last energy bound tend to zero. Commutation and \(q_m(Wz)\le q_m(z)\) give the same convergence with \(1\) replaced by \(p(W)1\). Cyclicity of \(1\) and \(\|I-Q\|\le1+4^s\) extend it to every fixed \(y\). Hence
\[
\limsup_m q_m(y)\le 3^{-s/2}\|y\|.
\]
Letting \(s\to\infty\) proves the claimed impossibility.

**Exact test prediction.** The same estimates give a family of limits: at \(t_m=1/(b r_{m+s})\), every fixed \(y\) has \(q_m(y)^2\to3^{-s}\|y\|^2\). Indeed, \(r_{m+s}/b\le r_m\to0\), so the projection lower bound and polynomial upper bound match. For \(s=1\), Turn 5 gave these certified intervals for \(q_m(y)^2/\|y\|^2\), using the fixed non-cylinder probe \(x=\sum_{i\ge0}2^{-i-1}(3\,1_{\{\mathrm{digit}\ i=0\}}-1)\):

| \(n\) | \(t\) | \(y=1\) | \(y=x\) |
|---:|---:|---:|---:|
| 3 | \(2^{31}\) | \([0.33532645,0.33597750]\) | \([0.51260172,0.51325277]\) |
| 9 | \(2^{123}\) | \([0.33333333,0.33333334]\) | \([0.36142540,0.36142541]\) |

**Lean status.** The exact Lean texts for the kernel criterion, scale and approximation lemmas, Gram factor estimates, and invisible-prefix bound are in Turns 2, 3, 4, and 7. Those declarations produced no local errors, but none of the enclosing runs compiled cleanly: the supplied `strip_polynomial_factors` used induction alternative `h` where the runner expected `ind`. The concrete ternary impossibility proof above is analytic, not an end-to-end Lean theorem. It rules out this separator, not invariant subspaces of \(W\).
