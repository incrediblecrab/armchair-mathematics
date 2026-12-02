REPORT:
**No counterexample in either family.** Exact incidence inversion gave eight distinct negative zeros for every one of the 60 ternary rotation classes, covering all \(2^9\) sign patterns, and for all 16 binary retention masks. This rules out the proposed families as counterexamples, not a counterexample elsewhere.

**Common exact certificate.** Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). In all 76 cases, \(G\) had signs \(+,-,+,-\) at \(0,-1/32,-1/4,-1\), respectively, and positive quartic coefficient. Thus \(G\) has one root in each of the four intervening intervals down to \(-\infty\). Each such root \(t<0\) gives two distinct negative reciprocal roots of \(H^*\), since \(x+x^{-1}=t^{-1}-2<-2\). Exact root counting on \(H^*\) itself also returned eight in every case.

With **only \(\lambda_0,\lambda_1\) positive**, field elimination confirmed the predicted local ranks: \(\{A_i,B_i,e_{i+1},e_{i+2}\}\) has rank three at a positive sign and four at a negative sign. The two adjacent four-circuits span rank five. The lattice has 263,974 flats, and its ascending \(G\)-coefficients are
\[
(227633,\ 35911451,\ 405321737,\ 660026693,\ 90355128).
\]
For the binary lift with all four optional columns retained, there are 622,937 flats and the corresponding coefficients are
\[
(3494696,\ 253926146,\ 1946778152,\ 2533422820,\ 307830360).
\]

These polynomials used actual finite-field spans, not matching ranks. On flat containment intervals of rank difference \(d\), the inversion solved \(A H^*=Z(-x)\) with \(A_{FG}=(-1)^d(1+x+\cdots+x^d)\) and \(Z(-x)_{FG}=(-x)^d\), taking the bottom-to-top entry. Determinant cancellation occurred as intended but did not break the common root separation.
