REPORT:

Failure of the periodic estimate would produce **one** divergence-free \(a\in H^1(\mathbb T_L^3)\) and one \(g\in L^2(0,H;L^2(\mathbb T_L^3))\) for which there is no mild solution in \(C([0,H];L^4)\). The compactness argument gives this implication without strong \(H^1\) convergence of the initial data or strong \(L^2\) convergence of the forces. It does not decide `Problem.P`.

**Identification of the limit.** Fix \(\nu,L,H,M_0,K\). Take smooth solutions \(V_n\) on \([0,h_n]\), \(h_n\le H\), with initial and force norms bounded by \(M_0,K\), respectively, but with \(\sup_{t\le h_n}\|V_n(t)\|_{H^1}\to\infty\). Extend only the forces by zero after \(h_n\). Passing to a subsequence gives \(a_n=V_n(0)\rightharpoonup a\) in \(H^1\) and \(g_n\rightharpoonup g\) in \(L^2_tL^2_x\). The limit data obey the same bounds, and \(a\) is divergence-free.

Write \(S(t)=e^{\nu t\Delta}\), let \(\Pi\) be the periodic Leray projection, and put
\[
z_n(t)=S(t)a_n+\int_0^t S(t-r)\Pi g_n(r)\,dr.
\]
Heat contraction gives \(\|z_n(t)\|_2\le M_0+\sqrt H K\). Testing the Stokes equation by \(-\Delta z_n\) gives
\[
\|\nabla z_n(t)\|_2^2+\nu\int_0^t\|\Delta z_n\|_2^2\,dr
\le M_0^2+\nu^{-1}K^2.
\]
Consequently \(\partial_tz_n=\nu\Delta z_n+\Pi g_n\) is bounded in \(L^2_tL^2_x\). Time increments are \(O(|t-s|^{1/2})\) in \(L^2\); interpolating with the uniform \(L^6\) bound gives \(O(|t-s|^{1/8})\) in \(L^4\). Since \(H^1\Subset L^4\) on the fixed torus, Arzelà–Ascoli gives compactness in \(C([0,H];L^4)\), including at zero.

For every fixed \(t\) and \(q\in L^2\), the force contribution to \(\langle z_n(t),q\rangle\) tests \(g_n\) against the fixed \(L^2_tL^2_x\) function \(r\mapsto\mathbf1_{[0,t]}(r)\Pi S(t-r)q\). The initial contribution tests \(a_n\) against \(S(t)q\). Thus every compactness limit is precisely
\[
z(t)=S(t)a+\int_0^t S(t-r)\Pi g(r)\,dr,
\qquad \epsilon_n:=\|z_n-z\|_{C_tL^4_x}\longrightarrow0.
\]

**Transfer on short intervals.** Suppose the limit problem admits a mild solution \(U\in C([0,H];L^4)\), and set \(M=\sup_{t\le H}\|U(t)\|_4\). On \(I=[s,s+\delta]\), \(\delta\le1\), its bilinear Duhamel operator satisfies
\[
\|B_s(u,w)\|_{C(I;L^4)}
\le C_{\nu,L}\delta^{1/8}\|u\|_{C(I;L^4)}\|w\|_{C(I;L^4)}.
\]
Indeed \(u\otimes w\in L^2\). Acting on this tensor, \(S(\tau)\Pi\operatorname{div}\) costs \(C\tau^{-1/2}\) into \(L^2\) and \(C\tau^{-1}\) into \(L^6\), by the Fourier multiplier bounds and \(H^1\hookrightarrow L^6\). Interpolation gives \(\tau^{-7/8}\) into \(L^4\), whose time integral is \(8\delta^{1/8}\).

Restart both mild equations at \(s\). The difference of their linear terms at \(t\) is
\[
S(t-s)(V_n(s)-U(s))+(z_n-z)(t)-S(t-s)(z_n-z)(s).
\]
Hence, writing \(e_s=\|V_n(s)-U(s)\|_4\) and \(y(t)=\sup_{s\le r\le t}\|V_n(r)-U(r)\|_4\), heat contraction and the bilinear estimate give
\[
y(t)\le e_s+2\epsilon_n+C_{\nu,L}\delta^{1/8}(2M+y(t))y(t).
\]
Choose \(\delta\) so that \(C_{\nu,L}\delta^{1/8}(2M+1)\le1/2\). If \(e_s+2\epsilon_n<1/2\), continuity rules out a first crossing of \(y=1\), and then \(y(t)\le2(e_s+2\epsilon_n)\). Since \(e_0\le\epsilon_n\), induction over a fixed finite partition, truncated at \(h_n\), gives
\[
\sup_{t\le h_n}\|V_n(t)-U(t)\|_4\longrightarrow0.
\]
No continuation of \(V_n\) past \(h_n\) was used.

**Recovery of \(H^1\).** Put \(Y_n=\|\nabla V_n\|_2^2\). Each spatial derivative has zero mean, so Sobolev–Poincaré and interpolation give
\(\|\nabla V_n\|_4\le C_L\|\nabla V_n\|_2^{1/4}\|\Delta V_n\|_2^{3/4}\).
When testing by \(-\Delta V_n\), the convection term therefore costs at most
\(C_L\|V_n\|_4Y_n^{1/8}\|\Delta V_n\|_2^{7/4}\). Young's inequality with exponents \(8/7,8\) yields
\[
Y_n'+\nu\|\Delta V_n\|_2^2
\le C_L\nu^{-7}\|V_n\|_4^8Y_n+2\nu^{-1}\|g_n\|_2^2.
\]
For large \(n\), the transferred \(L^4\) bound is \(M+1\). Gronwall bounds \(Y_n\) through \(h_n\) by
\[
(M_0^2+2\nu^{-1}K^2)\exp\!\big(C_L\nu^{-7}(M+1)^8H\big).
\]
The \(L^2\) part is bounded by the \(L^4\) bound on the finite-volume torus. This contradicts the chosen sequence. Crucially, \(M\) need only be finite for **that one limit**, not known uniformly in advance.

The missing step is continuation of the limit solution through \(H\). The same bilinear estimate gives local contraction: the restarted linear term is bounded by \(\|U(s)\|_4+2\|z\|_{C_tL^4_x}\), so bounded restart norms give a common positive lifespan, truncated at \(H\). Thus a bad sequence would force the maximal limit solution's \(L^4\) norm to diverge at some \(T_*\le H\). But the force \(g\) need only be \(L^2\), and existence for each smooth approximant supplies neither continuation for \(g\) nor a uniform restart bound. Energy control gives \(L^{8/3}_tL^4_x\), not the \(L^8_tL^4_x\) control needed in the displayed Gronwall estimate. This establishes a conditional reduction, not a Lean proof of `answer_P` or `answer_notP`.
