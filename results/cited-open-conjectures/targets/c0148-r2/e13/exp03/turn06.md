REPORT:

**No Wilson counterexample exists for this source–target family.** For every \(a\ge3\) and \(H\ge1\), put \(h=a+H\), \(\mu=(a,2)\), and \(\lambda=(a-1,2,1)\). The exact Schur coefficient factors as
\[
\boxed{
[s_\lambda]\frac{q^{h(a+4)}J_\mu(X;q,q^{-h})}{(q-1)^{a+2}}
=
q^{\binom{a-1}{2}+1}
[2]_q[a-2]_q[h]_q^2[h+1]_q[a+2H+2]_q^2
\prod_{j=H+4}^{h}[j]_q .
}
\]
Every factor is a positive \(q\)-integer apart from the monomial shift. Thus every coefficient on the support is strictly positive, not just the central one.

**Exact certificate.** Write \(Y=1+q+\cdots+q^{h-1}\) and \(E_j=e_j[Y+zY]\). In the three-term specialization \(f_\lambda=U_0B_0-U_1B_1+U_2B_2\) of (5.1), dual Jacobi–Trudi gives
\[
B_p=[z^p]\bigl(E_{a-1}(E_2E_1-E_3)-E_aE_1^2+E_{a+1}E_1\bigr).
\]
Expanding only through \(z^2\), the exact computation gave, with \(q\)-subscripts suppressed,
\[
\frac{f_\lambda}{U_0B_0}
=\frac{[2][3][a+1][a+2H+2]^2}
{[H+2][H+3][a+2][h+1][h+2]}.
\]
After clearing denominators the residual was identically zero in \(\mathbb Z[q,X,T]\), with \(X=q^a,\ T=q^H\); this was a symbolic check, not interpolation. Cancelling against \(U_0=[a+2][a-1]![h][h+1]\) and the hook-content product for \(B_0=s_{\lambda'}[Y]\) gives the boxed formula. For example, \(a=4,H=1,d=20\) gives \(27365-15220+4390=16535\).

**The fixed-\(H\) central prediction is confirmed.** At \(q=1\), hook-content gives the limiting mass ratios \(2H/(H+2)\) and \(H(H+1)/((H+2)(H+3))\) for terms 1 and 2 relative to term 0. These also hold at \(d=\lfloor D/2\rfloor\): after removing the common monomial and \([a-3]!\), the nonnegative residuals have degree at most \((H+9)a+4H-11\). For fixed \(H\) this is \(O_H(a)\), across which the factorial’s central coefficients are asymptotically equal by its local limit theorem on scale \(a^{3/2}\). Hence
\[
\lim_{a\to\infty}\frac{N_0(d)-N_1(d)+N_2(d)}{N_0(d)}
=\frac{6}{(H+2)(H+3)}>0.
\]
The margin shrinks as \(H\) grows, but the exact factorization rules out a sign change anywhere in this family. It does not settle Wilson’s conjecture for other Schur targets.
