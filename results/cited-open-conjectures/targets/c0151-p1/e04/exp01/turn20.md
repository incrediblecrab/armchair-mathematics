REPORT:

**No counterexample found. The moment certificate succeeds where all 15 consecutive-triple cuts fail**, including on a region where all 15 weights vary independently. This supports (3) but does not settle it on the unrestricted simplex.

**Explicit full-support example.** Index the cells modulo 15, join cells at cyclic distance at least 4, and give them independent-set sizes
\[
w=(51,10,1,1,10,\;50,11,1,1,10,\;50,10,1,1,10).
\]
Here \(N=218\) and \(\omega=3\): cells \(0,5,10\) form a triangle, while four cyclic gaps of at least 4 cannot fit. For \(Q=A\operatorname{diag}(w)\), whose nonzero eigenvalues are those of the blow-up,
\[
(P,T,U)=(\operatorname{tr}Q^2,\operatorname{tr}Q^3,\operatorname{tr}Q^4)
=(30336,2008680,435173400).
\]
The **maximum** over all 15 cuts of \(4N^2(4N^2-6P-6e)+81e^2\) is \(-709943\), so every cut fails. Yet the weighted Rayleigh quotient with \(h=(2,2,1,1,2)\) repeated three times gives \(\rho\ge59666/427>419/3\). Substituting \(r=419/3\) into the moment certificate gives the exact positive margin
\[
\Delta:=4N^2/9-s^+
\;\ge\;4N^2/9-P+\frac{(r^3-T)^2}{U-r^4}
=\frac{703201876721}{4427380679}>0.
\]
Independently, rational isolation of all seven positive roots gives \(1262.384798<\Delta<1262.384799\).

**Search coverage.** Twelve integer assignments on each of the \(32767\) nonempty supports, plus \(122880\) assignments concentrated near balanced tripartite weights, gave **302979** triangle-containing tests with \(9P>4N^2\). Of these, **251** failed every cut, including **11** with full support. All 302979 passed the moment test by exact integer arithmetic with trial vector \(h=(3Q+NI)Q\mathbf1\); none required treating a floating-point eigenvalue as a certificate.

Two continuous exclusions go beyond sampling. For **arbitrary three-level weights**, exact quadratic cut tests on the \(481598\) dihedral bracelets, splitting into order cones when needed, left only the rank pattern \((0,0,1,2,1)\) repeated three times. Its cleared moment-certificate polynomial has no negative coefficients in the three nonnegative level increments. Separately, allow each cell of residue \(0,\ \pm1,\ \pm2\bmod 5\) to vary **independently** in \([5970,6030], [995,1005], [0,10]\), respectively. Rational interval bounds certify that every cut fails throughout this box, yet \(\Delta/N^2\ge3601/10^6\) throughout, including its boundary supports.

The closest approach is not a crossing. For integer \(t\ge50\), take
\[
w=(t^3+8t^2,2t^2,1,2,3t^2,\ t^3+4t^2,4t^2,3,4,5t^2,\ t^3,6t^2,5,6,t^2).
\]
All 15 cuts fail, but the moment margin is strictly positive and asymptotic to \(64t^4/3\). The characteristic polynomial gives the **actual** limit \(\Delta/t^4\to160/3\). Thus the normalized margin tends to zero from the side predicted by (3), even with unequal weights and full support.
