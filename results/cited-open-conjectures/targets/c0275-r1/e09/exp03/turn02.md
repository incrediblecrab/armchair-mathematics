REPORT:

**No counterexample.** The parallel-strip projection holds symbolically for the specified nonrealizable \(A'\), with exponent \(-19\), not \(-35\). Independently, the \(67\times67\) common-face determinant agrees with formula (2) as an integer polynomial:
\[
\det S_q=[10]_t^{13}[8]_t^4[7]_t^6[6]_t^4,\qquad t=q^2.
\]

**Object.** Start with \(A,B,C=(0,0),(1,0),(3,0)\), \(D,E,F=(0,1),(2,1),(7,1)\), and \(X=AE\cap BD,\ Y=AF\cap CD,\ Z=BF\cap CE\). Change only the increasing homogenized triple \(XYZ\) from zero to positive to obtain \(P\). The signed Grassmann–Plücker checks passed. The eight retained incidences force \(XYZ\) collinear by Pappus, so \(P\) is nonrealizable. Dualize \(P\), positively lex-extend by \(g\) in order \(ABCDEFXYZ\), dualize back to obtain \(A\), then extend by \(x=[X^+,g^+]\). The result \(A'\) has \(P\) as a minor. Every enumerated feasible covector of \(A'\) had an independent zero set, verifying normal crossing.

**Strip projection.** Infinity-face enumeration gave 35 strip topes. Exactly 16 were unbounded, each with both outer neighbors unbounded. Of the 19 bounded strips, 12 had one unbounded outer neighbor and seven had none. In outer-sign order \((--,++)\), the projection coefficients for the strip \((-,+)\) were
\[
\frac{b(1-a^2)}{1-a^2b^2},\qquad \frac{a(1-b^2)}{1-a^2b^2}.
\]
Subtracting these projections kills every strip–outer pairing and leaves the strip Gram block \(\gamma V(A/X)\): all other coordinates contribute the same separation monomial to each local pairing. Thus the full determinant receives \(\gamma^{35}\), while the unbounded determinant receives only \(\gamma^{16}\). Their quotient gives exactly
\[
R(A')=R(A)|_{b_X=ab}\,R(A/X)\,\gamma^{-19}.
\]

**Independent polynomial certificate.** Counting common feasible faces over ordered pairs of bounded topes gave incidence totals \(2886,2358,672,67\) in dimensions \(0,1,2,3\). These counts were accumulated pair by pair to form \(S_q\); the RHS exponents were computed separately from matroid ranks using the **dual** restriction invariant. The determinant is even in \(q\) and has degree at most \(201\) in \(t\). Both sides agreed at all 202 squares \(t=0^2,\ldots,201^2\) modulo each of the first 12 primes above \(10^9\). Their product is 359 bits, exceeding the 358-bit bound on every coefficient of the difference from the Leibniz expansion. This certifies equality over \(\mathbb Z[t]\), not just at sampled weights. The strip construction therefore supports (2) on this object without deciding the general conjecture.
