REPORT:

**No counterexample.** The line dependency and private-slot collision interact in the gamma polynomial \(G\), but all eight specified geometries have simple negative dual Chow roots for **every** choice of the nine block sizes \(n_i\ge2\). This rules out the proposed family as a source of counterexamples, not a counterexample elsewhere.

**The interaction survives.** Write \(G_{c\ell}\) with \(\ell=1\) when \(789\) is a line, and \(c=1\) when \(g(9)=1\) at rank 9 or \(g(9)=g(8)\) at rank 10. The rank-9 count vector \((0,0,0,0,0,0,1,1,2)\) has rank 3 exactly when \(c=\ell=1\), and rank 4 otherwise. With all block sizes two, the coefficients of \(G_{11}-G_{10}-G_{01}+G_{00}\), in ascending powers of \(y\), are:

| Rank | Mixed difference |
|---|---|
| 9 | \((-176,-48386,-783147,-1732811,-314612)\) |
| 10 | \((-336,-193104,-5097853,-20411192,-11707698)\) |

**Exact root certificate.** Put \(z_i=n_i-2\). A chain of flat types chooses at most one singleton per block: if the singleton persists through several flats, it must be the same element. Thus \(G\) is multi-affine in the nine \(z_i\). The following minima are over all eight geometries; the middle column includes all \(512\) squarefree size monomials per geometry.

| Signed quantity | Minimum size-monomial coefficient | Minimum constant term in the \(z_i\) |
|---|---:|---:|
| \(G(0)\) | 0 | 2807 |
| \(-26^4G(-1/26)\) | 0 | 3347838832 |
| \(5^4G(-1/5)\) | 0 | 87419674 |
| \(-G(-1)\) | 0 | 11520742 |
| \([y^4]G\) | 0 | 5324099 |

Every row is therefore strictly positive for \(z_i\ge0\). The quartic \(G\) has one root in each of \((-\infty,-1),(-1,-1/5),(-1/5,-1/26),(-1/26,0)\), exhausting its degree. Each gives two distinct negative reciprocal roots of \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). Hence \(H^*\) has **eight simple negative roots at rank 9 and nine at rank 10**, the additional root being \(-1\). On the two requested grids, all 216 quartics also had squarefree degree four and Sturm variations \((4,0,0)\) at \((-\infty,0,+\infty)\).

**Reproduction from the characteristic kernel.** Enumerate counts \(0,1,2\) per block, where \(2\) represents the full block. Apply the stated minimum-rank formula and truncate; retain a type as a flat exactly when every increment of a nonfull coordinate raises rank. Put \(U_0=U_1=1\), \(U_d=U_{d-1}-yU_{d-2}\). Starting with \(A_{\hat0}=1\), compute for each nonempty proper flat \(F\)
\[
A_F=\sum_{W<F}(-1)^{d+1}U_d A_W,\qquad d=\operatorname{rk}F-\operatorname{rk}W.
\]
At the top use \(U_{d-1}\) instead of \(U_d\) to obtain \(G\). These are Propositions 4.6–4.7 in the gamma basis, since \(1+x+\cdots+x^d=(1+x)^dU_d(x/(1+x)^2)\). When summing by type, each coordinate where \(W\) is a singleton and \(F\) is full contributes \(2+z_i\); every other compatible coordinate contributes one. This gives the integer coefficients used in the certificate.
